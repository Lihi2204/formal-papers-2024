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

public import PaperLib.Geometry.Contact.CRHeisenbergWitness
public import PaperLib.Geometry.Contact.GeneralizedContactExamples

import PaperLib.Geometry.Manifold.CartanCalculus
import TauCeti.Geometry.Manifold.DifferentialForm.VectorField
import TauCeti.Geometry.Manifold.Riemannian.Killing.Basic
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Section 2: Contact, k-Contact, Sasakian, and CR Preliminaries

Formalization of Section 2 (`main.tex` lines 98--161) of Janet Talvacchia,
*"CR manifolds, k-contact manifolds, and generalized Sasakian structures"* (`arXiv:2408.13835v1`),
strictly inside `namespace Papers.arxiv_2408_13835`.

## Main results

- `AreContactEquivalent` and equivalence-relation theorems (`areContactEquivalent_refl`,
  `areContactEquivalent_symm`, `areContactEquivalent_trans`).
- `lieDerivPhi`: Lie derivative `(L_ξ φ)(X) = [ξ, φ X] - φ [ξ, X]` of the structure endomorphism
  along the Reeb vector field.
- `isKContact_iff_lieDerivPhi_eq_zero`: a contact metric structure is k-contact if and only if
  `L_ξ φ = 0` (`main.tex` line 117).
- `lieDerivPhi_eq_zero_iff_bracket_ξ_dOneZero`: for a contact metric structure, `L_ξ φ = 0` if and
  only if `[ξ, D^{(1,0)}] ⊆ D^{(1,0)}` (`main.tex` line 130, first condition of `(*)`).
- `isInvolutiveComplexDistribution_dOneZero_of_bracket_mem`: local-frame criterion for
  involutivity of `D^{(1,0)}` via `[Z_i, Z_j] ∈ D^{(1,0)}` (`main.tex` line 131).
- `isNormal_iff_bracket_ξ_and_dOneZero` and `isSasakian_iff_isKContact_and_involutive_dOneZero`:
  formula `(*)` (`main.tex` line 130) splitting normality / Sasakianity of a contact metric
  structure into k-contact (`[ξ, D^{(1,0)}] ⊆ D^{(1,0)}`) and involutivity of `D^{(1,0)}`.
- `contactForm_mextDeriv_not_bijective`, `contactForm_mextDeriv_not_isSymplectic`, and
  `heisenberg_mextDeriv_not_bijective`: Source Discrepancy 1 refuting the claim (`main.tex`
  lines 160, 326)
  that `dη` is nondegenerate / invertible on `TM`.
-/

public section

noncomputable section

open Bundle Filter Function Module Set TauCeti TauCeti.Manifold VectorField
open PaperLib.GeneralizedContact CRGeometry
open scoped ContDiff InnerProductSpace Manifold TensorProduct Topology

namespace Papers.arxiv_2408_13835

section ContactEquivalence

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- Two smooth `1`-forms `α₁, α₂` on `M` are **contact equivalent** (`main.tex` line 102) when
there exists a nowhere-vanishing smooth real function `f` such that `α₂ = f • α₁`. -/
def AreContactEquivalent (α₁ α₂ : SmoothForm I M ℝ 1) : Prop :=
  ∃ f : C^∞⟮I, M; ℝ⟯, (∀ x : M, f x ≠ 0) ∧ α₂ = f • α₁

/-- Definitional unfolding of `AreContactEquivalent`. -/
theorem areContactEquivalent_def (α₁ α₂ : SmoothForm I M ℝ 1) :
    AreContactEquivalent α₁ α₂ ↔
      ∃ f : C^∞⟮I, M; ℝ⟯, (∀ x : M, f x ≠ 0) ∧ α₂ = f • α₁ :=
  Iff.rfl

/-- Contact equivalence is reflexive. -/
theorem areContactEquivalent_refl (α : SmoothForm I M ℝ 1) :
    AreContactEquivalent α α :=
  ⟨1, fun _ ↦ one_ne_zero, (one_smul _ _).symm⟩

/-- Contact equivalence is symmetric. -/
theorem areContactEquivalent_symm {α₁ α₂ : SmoothForm I M ℝ 1}
    (h : AreContactEquivalent α₁ α₂) : AreContactEquivalent α₂ α₁ := by
  rcases h with ⟨f, hf, rfl⟩
  let finv : C^∞⟮I, M; ℝ⟯ :=
    ⟨fun x ↦ (f x)⁻¹, fun x ↦ (f.contMDiff.contMDiffAt (x := x)).inv₀ (hf x)⟩
  have hmul : finv * f = 1 := by ext x; exact inv_mul_cancel₀ (hf x)
  refine ⟨finv, fun x ↦ inv_ne_zero (hf x), ?_⟩
  rw [smul_smul, hmul, one_smul]

/-- Contact equivalence is transitive. -/
theorem areContactEquivalent_trans {α₁ α₂ α₃ : SmoothForm I M ℝ 1}
    (h₁₂ : AreContactEquivalent α₁ α₂) (h₂₃ : AreContactEquivalent α₂ α₃) :
    AreContactEquivalent α₁ α₃ := by
  rcases h₁₂ with ⟨f, hf, rfl⟩
  rcases h₂₃ with ⟨g, hg, rfl⟩
  exact ⟨g * f, fun x ↦ mul_ne_zero (hg x) (hf x), smul_smul g f α₁⟩

/-- Contact-equivalent `1`-forms define the same kernel distribution `ker α₁ = ker α₂`. -/
theorem kerDistribution_eq_of_areContactEquivalent {α₁ α₂ : SmoothForm I M ℝ 1}
    (h : AreContactEquivalent α₁ α₂) (x : M) :
    α₁.kerDistribution x = α₂.kerDistribution x := by
  rcases h with ⟨f, hf, rfl⟩
  ext v
  simp only [SmoothForm.mem_kerDistribution, SmoothForm.smul_contMDiffMap_apply,
    smul_eq_mul, mul_eq_zero, hf x, false_or]

end ContactEquivalence

section LieDerivPhiDef

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- The Lie derivative `(L_ξ φ)(X) = [ξ, φ X] - φ [ξ, X]` of the structure endomorphism `φ` along
the Reeb vector field `ξ` (`main.tex` line 117). -/
@[expose] def lieDerivPhi (S : AlmostContactMetricStructure I M)
    (X : Π x : M, TangentSpace I x) (x : M) : TangentSpace I x :=
  mlieBracket I S.ξ (fun y ↦ S.φ y (X y)) x - S.φ x (mlieBracket I S.ξ X x)

/-- Definitional unfolding of `lieDerivPhi`. -/
theorem lieDerivPhi_def (S : AlmostContactMetricStructure I M)
    (X : Π x : M, TangentSpace I x) (x : M) :
    lieDerivPhi S X x =
      mlieBracket I S.ξ (fun y ↦ S.φ y (X y)) x - S.φ x (mlieBracket I S.ξ X x) :=
  rfl

end LieDerivPhiDef

section LieDerivPhiAndFormulaStar

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

omit [FiniteDimensional ℝ E] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem contMDiff_phi_apply (S : AlmostContactMetricStructure I M)
    {X : Π x : M, TangentSpace I x} (hX : ContMDiff I I.tangent ∞ (T% X)) :
    ContMDiff I I.tangent ∞ (T% fun y ↦ S.φ y (X y)) :=
  S.contMDiff_φ_apply hX

omit [FiniteDimensional ℝ E] in
private theorem contMDiff_inner_section
    {X Y : Π x : M, TangentSpace I x}
    (hX : ContMDiff I I.tangent ∞ (T% X)) (hY : ContMDiff I I.tangent ∞ (T% Y)) :
    ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ ⟪X y, Y y⟫_ℝ) :=
  ContMDiff.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y) hX hY

private theorem mextDeriv_etaSmoothForm_eq [T2Space M]
    {S : AlmostContactMetricStructure I M} (hS : S.IsContactMetric)
    {X Y : Π x : M, TangentSpace I x}
    (hX : ContMDiff I I.tangent ∞ (T% X)) (hY : ContMDiff I I.tangent ∞ (T% Y)) (x : M) :
    (mextDerivₗ I 1 (toSmoothAlmostContact S).etaSmoothForm).1 x ![X x, Y x] =
      2 * ⟪X x, S.φ x (Y x)⟫_ℝ := by
  have h1 := SmoothForm.mextDeriv_apply_one (φ := (toSmoothAlmostContact S).etaSmoothForm)
    ((hX.contMDiffAt (x := x)).mdifferentiableAt (by simp))
    ((hY.contMDiffAt (x := x)).mdifferentiableAt (by simp))
  have h2 := (S.isContactMetric_iff_twoDEta.mp hS) hX hY x
  rw [mextDerivₗ_apply, h1]
  simp only [SmoothAlmostContactStructure.etaSmoothForm_apply, toSmoothAlmostContact_η]
  rw [← S.twoDEta_def, h2, S.fundamentalForm_def]

omit [FiniteDimensional ℝ E] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem eta_mlieBracket_ξ_eq
    {S : AlmostContactMetricStructure I M} (hS : S.IsContactMetric)
    {X : Π x : M, TangentSpace I x} (hX : ContMDiff I I.tangent ∞ (T% X)) (x : M) :
    mvfderiv I (fun y ↦ S.η y (X y)) x (S.ξ x) = S.η x (mlieBracket I S.ξ X x) := by
  have h2 := (S.isContactMetric_iff_twoDEta.mp hS) S.contMDiff_ξ hX x
  simp only [← S.ξ_def] at h2
  rw [S.twoDEta_def, S.fundamentalForm_def, S.inner_ξ_left, S.η_φ, mul_zero] at h2
  have hconst : (fun y ↦ S.η y (S.ξ y)) = fun _ ↦ (1 : ℝ) := funext fun y ↦ S.η_ξ y
  rw [hconst, mvfderiv_const, zero_apply, sub_zero] at h2
  linarith

private theorem interior_ξ_mextDeriv_etaSmoothForm [T2Space M]
    {S : AlmostContactMetricStructure I M} (hS : S.IsContactMetric) :
    (mextDerivₗ I 1 (toSmoothAlmostContact S).etaSmoothForm).interior ⟨S.ξ, S.contMDiff_ξ⟩ = 0 := by
  have hξ : ContMDiff I I.tangent ∞ (T% S.ξ) := S.contMDiff_ξ
  ext x v
  obtain ⟨Y, hY_sm, hY_eq⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ (v 0)
  have hv : v = ![Y x] := by ext i; fin_cases i; exact hY_eq.symm
  rw [SmoothForm.interior_apply, hv,
    show Matrix.vecCons (({ toFun := S.ξ, contMDiff_toFun := hξ } :
        Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x) ![Y x] = ![S.ξ x, Y x] by
      ext i; fin_cases i <;> rfl,
    mextDeriv_etaSmoothForm_eq hS hξ hY_sm x, S.inner_ξ_left, S.η_φ, mul_zero,
    ZeroMemClass.coe_zero]
  rfl

private theorem lieDeriv_ξ_mextDeriv_etaSmoothForm [T2Space M]
    {S : AlmostContactMetricStructure I M} (hS : S.IsContactMetric) :
    SmoothForm.lieDeriv ⟨S.ξ, S.contMDiff_ξ⟩
      (mextDerivₗ I 1 (toSmoothAlmostContact S).etaSmoothForm) = 0 := by
  rw [SmoothForm.lieDeriv_eq_interior_mextDeriv_add,
    interior_ξ_mextDeriv_etaSmoothForm hS, map_zero, add_zero]
  have hdd : mextDerivₗ I 2 (mextDerivₗ I 1 (toSmoothAlmostContact S).etaSmoothForm) = 0 := by
    ext x v
    rw [mextDerivₗ_apply, mextDerivₗ_apply, SmoothForm.mextDeriv_mextDeriv, ZeroMemClass.coe_zero]
  rw [hdd, SmoothForm.interior_zero]

private theorem mvfderiv_inner_phi_identity [T2Space M]
    {S : AlmostContactMetricStructure I M} (hS : S.IsContactMetric)
    {X Y : Π x : M, TangentSpace I x}
    (hX : ContMDiff I I.tangent ∞ (T% X)) (hY : ContMDiff I I.tangent ∞ (T% Y)) (x : M) :
    (mvfderiv I (fun y ↦ ⟪X y, S.φ y (Y y)⟫_ℝ) x (S.ξ x) -
        ⟪mlieBracket I S.ξ X x, S.φ x (Y x)⟫_ℝ -
        ⟪X x, mlieBracket I S.ξ (fun y ↦ S.φ y (Y y)) x⟫_ℝ) +
      ⟪X x, lieDerivPhi S Y x⟫_ℝ = 0 := by
  have hξ : ContMDiff I I.tangent ∞ (T% S.ξ) := S.contMDiff_ξ
  let ξs : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ := ⟨S.ξ, hξ⟩
  let Xs : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ := ⟨X, hX⟩
  let Ys : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ := ⟨Y, hY⟩
  let dη := mextDerivₗ I 1 (toSmoothAlmostContact S).etaSmoothForm
  have hL0 : SmoothForm.lieDeriv ξs dη = 0 := lieDeriv_ξ_mextDeriv_etaSmoothForm hS
  have hstep := SmoothForm.lieDeriv_interior ξs Xs dη
  rw [hL0, SmoothForm.interior_zero, add_zero] at hstep
  have heval := congrArg (fun η₀ : SmoothForm I M ℝ 1 ↦ η₀.1 x ![Ys x]) hstep
  rw [SmoothForm.lieDeriv_apply_one ξs Ys (dη.interior Xs) x] at heval
  change mvfderiv I (fun y ↦ (dη.interior Xs).1 y ![Y y]) x (S.ξ x) -
      (dη.interior Xs).1 x ![mlieBracket I S.ξ Y x] =
    (dη.interior ((LieAlgebroid.tangent I M).bracket ξs Xs)).1 x ![Y x] at heval
  have hf : (fun y ↦ (dη.interior Xs).1 y ![Y y]) = fun y ↦ 2 * ⟪X y, S.φ y (Y y)⟫_ℝ :=
    funext fun y ↦ by
      rw [SmoothForm.interior_apply]
      exact mextDeriv_etaSmoothForm_eq hS hX hY y
  have h1 : (dη.interior Xs).1 x ![mlieBracket I S.ξ Y x] =
      2 * ⟪X x, S.φ x (mlieBracket I S.ξ Y x)⟫_ℝ := by
    rw [SmoothForm.interior_apply]
    exact mextDeriv_etaSmoothForm_eq hS hX (VectorField.contMDiff_mlieBracket hξ hY) x
  have h2 : (dη.interior ((LieAlgebroid.tangent I M).bracket ξs Xs)).1 x ![Y x] =
      2 * ⟪mlieBracket I S.ξ X x, S.φ x (Y x)⟫_ℝ := by
    rw [SmoothForm.interior_apply, LieAlgebroid.tangent_bracket_apply]
    exact mextDeriv_etaSmoothForm_eq hS (VectorField.contMDiff_mlieBracket hξ hX) hY x
  have hderiv : mvfderiv I (fun y ↦ (dη.interior Xs).1 y ![Y y]) x (S.ξ x) =
      2 * mvfderiv I (fun y ↦ ⟪X y, S.φ y (Y y)⟫_ℝ) x (S.ξ x) := by
    rw [hf]
    have hsm := mvfderiv_mul (I := I) (x := x)
      (mdifferentiableAt_const (c := (2 : ℝ)))
      ((contMDiff_inner_section hX (contMDiff_phi_apply S hY)).contMDiffAt (x := x)
        |>.mdifferentiableAt (by simp))
    change mvfderiv I (fun y ↦ (2 : ℝ) * ⟪X y, S.φ y (Y y)⟫_ℝ) x (S.ξ x) = _
    have hsm' := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L (S.ξ x)) hsm
    simp only [mvfderiv_const, add_apply, smul_apply, smul_eq_mul, zero_apply, mul_zero,
      add_zero] at hsm'
    exact hsm'
  rw [hderiv, h1, h2] at heval
  rw [lieDerivPhi_def, inner_sub_right]
  linarith

private theorem mvfderiv_inner_smul_ξ
    {S : AlmostContactMetricStructure I M} (hS : S.IsContactMetric)
    {X : Π x : M, TangentSpace I x} (hX : ContMDiff I I.tangent ∞ (T% X))
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (x : M) :
    mvfderiv I (fun y ↦ ⟪X y, f y • S.ξ y⟫_ℝ) x (S.ξ x) =
      ⟪mlieBracket I S.ξ X x, f x • S.ξ x⟫_ℝ +
        ⟪X x, mlieBracket I S.ξ (fun y ↦ f y • S.ξ y) x⟫_ℝ := by
  have hinner : (fun y ↦ ⟪X y, f y • S.ξ y⟫_ℝ) = fun y ↦ f y * S.η y (X y) :=
    funext fun y ↦ by rw [inner_smul_right, S.inner_ξ_right]
  have hmul : mvfderiv I (fun y ↦ f y * S.η y (X y)) x (S.ξ x) =
      f x * mvfderiv I (fun y ↦ S.η y (X y)) x (S.ξ x) +
        S.η x (X x) * mvfderiv I f x (S.ξ x) := by
    have hd := mvfderiv_mul (I := I) (x := x)
      ((hf.contMDiffAt (x := x)).mdifferentiableAt (by simp))
      (((S.contMDiff_η_apply hX).contMDiffAt (x := x)).mdifferentiableAt (by simp))
    have h := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L (S.ξ x)) hd
    simp only [add_apply, smul_apply, smul_eq_mul] at h
    exact h
  have hbr : mlieBracket I S.ξ (fun y ↦ f y • S.ξ y) x =
      mvfderiv I f x (S.ξ x) • S.ξ x := by
    have hξ : ContMDiff I I.tangent ∞ (T% S.ξ) := S.contMDiff_ξ
    change mlieBracket I S.ξ (f • S.ξ) x = _
    rw [VectorField.mlieBracket_smul_right
        ((hf.contMDiffAt (x := x)).mdifferentiableAt (by simp))
        ((hξ.contMDiffAt (x := x)).mdifferentiableAt (by simp)),
      VectorField.mlieBracket_self, Pi.zero_apply, smul_zero, add_zero]
  rw [hinner, hmul, eta_mlieBracket_ξ_eq hS hX x, hbr, inner_smul_right, inner_smul_right,
    S.inner_ξ_right, S.inner_ξ_right]
  ring

/-- **Section 2 characterization of k-contact structures** (`main.tex` line 117): a contact metric
structure `S` is k-contact (`IsKillingField I S.ξ`) if and only if `L_ξ φ = 0` on all smooth
vector fields. -/
theorem isKContact_iff_lieDerivPhi_eq_zero [T2Space M]
    {S : AlmostContactMetricStructure I M} (hS : S.IsContactMetric) :
    S.IsKContact ↔
      ∀ ⦃X : Π x : M, TangentSpace I x⦄, ContMDiff I I.tangent ∞ (T% X) →
        ∀ x : M, lieDerivPhi S X x = 0 := by
  rw [S.isKContact_iff]
  constructor
  · intro ⟨_, hKill⟩ X hX x
    have hL_sm : ContMDiff I I.tangent ∞ (T% fun y ↦ lieDerivPhi S X y) :=
      (VectorField.contMDiff_mlieBracket S.contMDiff_ξ (contMDiff_phi_apply S hX)).sub_section
        (contMDiff_phi_apply S (VectorField.contMDiff_mlieBracket S.contMDiff_ξ hX))
    have hid := mvfderiv_inner_phi_identity hS hL_sm hX x
    have hk := hKill.mvfderiv_inner hL_sm (contMDiff_phi_apply S hX) x
    have hself : ⟪lieDerivPhi S X x, lieDerivPhi S X x⟫_ℝ = 0 := by linarith
    exact inner_self_eq_zero.mp hself
  · intro hL
    refine ⟨hS, ⟨S.contMDiff_ξ, fun X Y hX hY x ↦ ?_⟩⟩
    let Z : Π y : M, TangentSpace I y := fun y ↦ -S.φ y (Y y)
    have hZ : ContMDiff I I.tangent ∞ (T% Z) := (contMDiff_phi_apply S hY).neg_section
    have hηY : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ S.η y (Y y)) := S.contMDiff_η_apply hY
    have hdecomp : Y = (fun y ↦ S.φ y (Z y)) + (fun y ↦ S.η y (Y y) • S.ξ y) :=
      funext fun y ↦ by simp only [Pi.add_apply, Z, map_neg, S.φ_apply_φ]; abel
    have hid := mvfderiv_inner_phi_identity hS hX hZ x
    rw [hL hZ x, inner_zero_right, add_zero] at hid
    have hpart1 : mvfderiv I (fun y ↦ ⟪X y, S.φ y (Z y)⟫_ℝ) x (S.ξ x) =
        ⟪mlieBracket I S.ξ X x, S.φ x (Z x)⟫_ℝ +
          ⟪X x, mlieBracket I S.ξ (fun y ↦ S.φ y (Z y)) x⟫_ℝ := by linarith
    have hpart2 := mvfderiv_inner_smul_ξ hS hX hηY x
    have hsum : (fun y ↦ ⟪X y, Y y⟫_ℝ) =
        (fun y ↦ ⟪X y, S.φ y (Z y)⟫_ℝ) + (fun y ↦ ⟪X y, S.η y (Y y) • S.ξ y⟫_ℝ) :=
      funext fun y ↦ by
        have hY' := congrFun hdecomp y
        simp only [Pi.add_apply] at hY' ⊢
        rw [hY', inner_add_right, map_add, map_smul, S.η_φ, S.η_ξ, smul_eq_mul, mul_one, zero_add]
    have hmd1 : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ ⟪X y, S.φ y (Z y)⟫_ℝ) x :=
      (contMDiff_inner_section hX (contMDiff_phi_apply S hZ)).contMDiffAt (x := x)
        |>.mdifferentiableAt (by simp)
    have hmd2 : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ ⟪X y, S.η y (Y y) • S.ξ y⟫_ℝ) x :=
      (contMDiff_inner_section hX (hηY.smul_section S.contMDiff_ξ)).contMDiffAt (x := x)
        |>.mdifferentiableAt (by simp)
    have hbr_add : mlieBracket I S.ξ Y x =
        mlieBracket I S.ξ (fun y ↦ S.φ y (Z y)) x +
          mlieBracket I S.ξ (fun y ↦ S.η y (Y y) • S.ξ y) x := by
      conv_lhs => rw [hdecomp]
      exact VectorField.mlieBracket_add_right
        ((contMDiff_phi_apply S hZ).contMDiffAt (x := x) |>.mdifferentiableAt (by simp))
        ((hηY.smul_section S.contMDiff_ξ).contMDiffAt (x := x) |>.mdifferentiableAt (by simp))
    rw [hsum]
    have hadd := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L (S.ξ x)) (mvfderiv_add hmd1 hmd2)
    rw [hadd, add_apply, hpart1, hpart2, hbr_add, inner_add_right]
    have hY_at : Y x = S.φ x (Z x) + S.η x (Y x) • S.ξ x := by
      simpa using congrFun hdecomp x
    rw [hY_at, inner_add_right, map_add, map_smul, S.η_φ, S.η_ξ, smul_eq_mul, mul_one, zero_add]
    ring

omit [FiniteDimensional ℝ E] in
private theorem mem_dOneZero_iff_components (S : AlmostContactMetricStructure I M) (x : M)
    (z : ℂ ⊗[ℝ] TangentSpace I x) :
    z ∈ (toSmoothAlmostContact S).dOneZero x ↔
      S.η x (TauCeti.realPart _ z) = 0 ∧ S.η x (TauCeti.imaginaryPart _ z) = 0 ∧
        S.φ x (TauCeti.realPart _ z) = -TauCeti.imaginaryPart _ z := by
  rw [SmoothAlmostContactStructure.mem_dOneZero_iff_exists]
  constructor
  · rintro ⟨X, hX, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · simpa [TauCeti.realPart_tmul, TauCeti.imaginaryPart_tmul, toSmoothAlmostContact_η] using hX
    · simp only [map_sub, TauCeti.imaginaryPart_tmul, Complex.one_im, zero_smul, Complex.I_im,
        one_smul, zero_sub, map_neg, toSmoothAlmostContact_φ, S.η_φ, neg_zero]
    · simp only [map_sub, TauCeti.realPart_tmul, TauCeti.imaginaryPart_tmul, Complex.one_re,
        Complex.one_im, Complex.I_re, Complex.I_im, one_smul, zero_smul, sub_zero, zero_sub,
        neg_neg, toSmoothAlmostContact_φ]
  · rintro ⟨hre, him, hφ⟩
    refine ⟨TauCeti.realPart _ z, by simpa [toSmoothAlmostContact_η] using hre, ?_⟩
    apply TauCeti.complexification_ext
    · simp [TauCeti.realPart_tmul]
    · simp [TauCeti.imaginaryPart_tmul, toSmoothAlmostContact_φ, hφ]

omit [FiniteDimensional ℝ E] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem eta_lieDerivPhi_eq_zero
    {S : AlmostContactMetricStructure I M} (hS : S.IsContactMetric)
    {X : Π x : M, TangentSpace I x} (hX : ContMDiff I I.tangent ∞ (T% X)) (x : M) :
    S.η x (lieDerivPhi S X x) = 0 := by
  rw [lieDerivPhi_def, map_sub, S.η_φ, sub_zero,
    ← eta_mlieBracket_ξ_eq hS (contMDiff_phi_apply S hX) x]
  have h0 : (fun y ↦ S.η y (S.φ y (X y))) = fun _ ↦ (0 : ℝ) := funext fun y ↦ S.η_φ y (X y)
  rw [h0, mvfderiv_const]; rfl

/-- **First half of formula `(*)`** (`main.tex` line 130): for a contact metric structure `S`,
`L_ξ φ = 0` (equivalently `S.IsKContact`) if and only if `[ξ, D^{(1,0)}] ⊆ D^{(1,0)}`. -/
theorem lieDerivPhi_eq_zero_iff_bracket_ξ_dOneZero
    {S : AlmostContactMetricStructure I M} (hS : S.IsContactMetric) :
    (∀ ⦃X : Π x : M, TangentSpace I x⦄, ContMDiff I I.tangent ∞ (T% X) →
        ∀ x : M, lieDerivPhi S X x = 0) ↔
      (∀ ⦃Z : Π x : M, ℂ ⊗[ℝ] TangentSpace I x⦄,
        ContMDiff I I.tangent ∞ (T% fun x ↦ TauCeti.realPart _ (Z x)) →
        ContMDiff I I.tangent ∞ (T% fun x ↦ TauCeti.imaginaryPart _ (Z x)) →
        (∀ x, Z x ∈ (toSmoothAlmostContact S).dOneZero x) →
        ∀ x, complexMlieBracket I (fun y ↦ (1 : ℂ) ⊗ₜ[ℝ] S.ξ y) Z x ∈
          (toSmoothAlmostContact S).dOneZero x) := by
  have hξ1 : (fun y ↦ TauCeti.realPart (TangentSpace I y) ((1 : ℂ) ⊗ₜ[ℝ] S.ξ y)) = S.ξ :=
    funext fun y ↦ by simp [TauCeti.realPart_tmul]
  have hξ2 : (fun y ↦ TauCeti.imaginaryPart (TangentSpace I y) ((1 : ℂ) ⊗ₜ[ℝ] S.ξ y)) = 0 :=
    funext fun y ↦ by simp [TauCeti.imaginaryPart_tmul]
  constructor
  · intro hL Z hZre hZim hZD x
    have hre0 : ∀ y, S.η y (TauCeti.realPart _ (Z y)) = 0 :=
      fun y ↦ ((mem_dOneZero_iff_components S y (Z y)).mp (hZD y)).1
    have him0 : ∀ y, S.η y (TauCeti.imaginaryPart _ (Z y)) = 0 :=
      fun y ↦ ((mem_dOneZero_iff_components S y (Z y)).mp (hZD y)).2.1
    have hφeq : (fun y ↦ TauCeti.imaginaryPart _ (Z y)) =
        -(fun y ↦ S.φ y (TauCeti.realPart _ (Z y))) := funext fun y ↦ by
      have h := ((mem_dOneZero_iff_components S y (Z y)).mp (hZD y)).2.2
      rw [Pi.neg_apply, h, neg_neg]
    have hbr_re : TauCeti.realPart _ (complexMlieBracket I (fun y ↦ (1 : ℂ) ⊗ₜ[ℝ] S.ξ y) Z x) =
        mlieBracket I S.ξ (fun y ↦ TauCeti.realPart _ (Z y)) x := by
      rw [realPart_complexMlieBracket, hξ1, hξ2, VectorField.mlieBracket_zero_left]
      simp
    have hbr_im : TauCeti.imaginaryPart _ (complexMlieBracket I (fun y ↦ (1 : ℂ) ⊗ₜ[ℝ] S.ξ y) Z x) =
        mlieBracket I S.ξ (fun y ↦ TauCeti.imaginaryPart _ (Z y)) x := by
      rw [imaginaryPart_complexMlieBracket, hξ1, hξ2, VectorField.mlieBracket_zero_left]
      simp
    rw [mem_dOneZero_iff_components, hbr_re, hbr_im]
    refine ⟨?_, ?_, ?_⟩
    · rw [← eta_mlieBracket_ξ_eq hS hZre x,
        show (fun y ↦ S.η y (TauCeti.realPart _ (Z y))) = fun _ ↦ (0 : ℝ) from funext hre0,
        mvfderiv_const]; rfl
    · rw [← eta_mlieBracket_ξ_eq hS hZim x,
        show (fun y ↦ S.η y (TauCeti.imaginaryPart _ (Z y))) = fun _ ↦ (0 : ℝ) from funext him0,
        mvfderiv_const]; rfl
    · rw [hφeq, VectorField.mlieBracket_neg_right, neg_neg]
      exact (sub_eq_zero.mp (hL hZre x)).symm
  · intro hbr X hX x
    let Xd : Π y : M, TangentSpace I y := fun y ↦ X y - S.η y (X y) • S.ξ y
    have hXd_sm : ContMDiff I I.tangent ∞ (T% Xd) :=
      hX.sub_section ((S.contMDiff_η_apply hX).smul_section S.contMDiff_ξ)
    have hXd_ker : ∀ y, S.η y (Xd y) = 0 := fun y ↦ by simp [Xd, S.η_ξ]
    let Z : Π y : M, ℂ ⊗[ℝ] TangentSpace I y :=
      fun y ↦ (1 : ℂ) ⊗ₜ[ℝ] Xd y - Complex.I ⊗ₜ[ℝ] S.φ y (Xd y)
    have hZre_eq : (fun y ↦ TauCeti.realPart _ (Z y)) = Xd :=
      funext fun y ↦ by simp [Z, TauCeti.realPart_tmul]
    have hZim_eq : (fun y ↦ TauCeti.imaginaryPart _ (Z y)) = -(fun y ↦ S.φ y (Xd y)) :=
      funext fun y ↦ by simp [Z, TauCeti.imaginaryPart_tmul]
    have hmem := hbr (Z := Z)
      (fun y ↦ (hXd_sm y).congr_of_eventuallyEq
        (Eventually.of_forall fun z ↦ TotalSpace.ext rfl (heq_of_eq (congrFun hZre_eq z))))
      (fun y ↦ ((contMDiff_phi_apply S hXd_sm).neg_section y).congr_of_eventuallyEq
        (Eventually.of_forall fun z ↦ TotalSpace.ext rfl (heq_of_eq (congrFun hZim_eq z))))
      (fun y ↦ (SmoothAlmostContactStructure.mem_dOneZero_iff_exists _ _ _).mpr
        ⟨Xd y, by simpa [toSmoothAlmostContact_η] using hXd_ker y,
          by simp [toSmoothAlmostContact_φ]; rfl⟩)
      x
    rw [mem_dOneZero_iff_components] at hmem
    have hbr_re : TauCeti.realPart _ (complexMlieBracket I (fun y ↦ (1 : ℂ) ⊗ₜ[ℝ] S.ξ y) Z x) =
        mlieBracket I S.ξ Xd x := by
      rw [realPart_complexMlieBracket, hZre_eq, hξ1, hξ2, VectorField.mlieBracket_zero_left]
      simp
    have hbr_im : TauCeti.imaginaryPart _ (complexMlieBracket I (fun y ↦ (1 : ℂ) ⊗ₜ[ℝ] S.ξ y) Z x) =
        -mlieBracket I S.ξ (fun y ↦ S.φ y (Xd y)) x := by
      rw [imaginaryPart_complexMlieBracket, hZim_eq, hξ1, hξ2, VectorField.mlieBracket_zero_left]
      simp [VectorField.mlieBracket_neg_right]
    have hLXd : lieDerivPhi S Xd x = 0 := by
      have h3 := hmem.2.2
      rw [hbr_re, hbr_im, neg_neg] at h3
      rw [lieDerivPhi_def, h3, sub_self]
    have hφ_eq : (fun y ↦ S.φ y (X y)) = fun y ↦ S.φ y (Xd y) := funext fun y ↦ by
      simp [Xd, map_sub, map_smul, S.φ_ξ]
    have hX_split : X = Xd + (fun y ↦ S.η y (X y)) • S.ξ := funext fun y ↦ by simp [Xd]
    have hbr_split : mlieBracket I S.ξ X x =
        mlieBracket I S.ξ Xd x + mlieBracket I S.ξ ((fun y ↦ S.η y (X y)) • S.ξ) x := by
      conv_lhs => rw [hX_split]
      exact VectorField.mlieBracket_add_right
        ((hXd_sm.contMDiffAt (x := x)).mdifferentiableAt (by simp))
        (((S.contMDiff_η_apply hX).smul_section S.contMDiff_ξ).contMDiffAt (x := x)
          |>.mdifferentiableAt (by simp))
    have hbr_sm : S.φ x (mlieBracket I S.ξ ((fun y ↦ S.η y (X y)) • S.ξ) x) = 0 := by
      have hξ_sm : ContMDiff I I.tangent ∞ (T% S.ξ) := S.contMDiff_ξ
      rw [VectorField.mlieBracket_smul_right
          (((S.contMDiff_η_apply hX).contMDiffAt (x := x)).mdifferentiableAt (by simp))
          ((hξ_sm.contMDiffAt (x := x)).mdifferentiableAt (by simp)),
        VectorField.mlieBracket_self, Pi.zero_apply, smul_zero, add_zero, map_smul, S.φ_ξ,
        smul_zero]
    rw [lieDerivPhi_def, hφ_eq, hbr_split, map_add, hbr_sm, add_zero]
    exact hLXd

omit [FiniteDimensional ℝ E] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem normalityTensor_ξ_left
    {S : AlmostContactMetricStructure I M} (hS : S.IsContactMetric)
    {X : Π x : M, TangentSpace I x} (hX : ContMDiff I I.tangent ∞ (T% X)) (x : M) :
    S.normalityTensor S.ξ X x = -S.φ x (lieDerivPhi S X x) := by
  simp only [S.normalityTensor_def, S.nijenhuisTorsion_def, S.twoDEta_def,
    show (fun y ↦ S.φ y (S.ξ y)) = 0 from funext fun y ↦ S.φ_ξ y,
    VectorField.mlieBracket_zero_left, Pi.zero_apply, map_zero, zero_add, sub_zero,
    show (fun y ↦ S.η y (S.ξ y)) = fun _ ↦ (1 : ℝ) from funext fun y ↦ S.η_ξ y,
    mvfderiv_const, zero_apply, eta_mlieBracket_ξ_eq hS hX x,
    sub_self, zero_smul, add_zero, lieDerivPhi_def, map_sub, S.φ_apply_φ]
  have h1 : S.φ x (S.φ x (mlieBracket I S.ξ X x)) =
      -mlieBracket I S.ξ X x + S.η x (mlieBracket I S.ξ X x) • S.ξ x := S.φ_apply_φ x _
  rw [← h1]
  abel

omit [FiniteDimensional ℝ E] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem normalityTensor_ker_ker
    {S : AlmostContactMetricStructure I M}
    {X Y : Π x : M, TangentSpace I x}
    (hXker : ∀ y, S.η y (X y) = 0) (hYker : ∀ y, S.η y (Y y) = 0) (x : M) :
    let ZX : Π y : M, ℂ ⊗[ℝ] TangentSpace I y :=
      fun y ↦ (1 : ℂ) ⊗ₜ[ℝ] X y - Complex.I ⊗ₜ[ℝ] S.φ y (X y)
    let ZY : Π y : M, ℂ ⊗[ℝ] TangentSpace I y :=
      fun y ↦ (1 : ℂ) ⊗ₜ[ℝ] Y y - Complex.I ⊗ₜ[ℝ] S.φ y (Y y)
    let br := complexMlieBracket I ZX ZY x
    S.normalityTensor X Y x =
      S.φ x (TauCeti.imaginaryPart _ br + S.φ x (TauCeti.realPart _ br)) -
        S.η x (TauCeti.realPart _ br) • S.ξ x := by
  intro ZX ZY br
  have h1 : (fun y ↦ TauCeti.realPart _ (ZX y)) = X :=
    funext fun y ↦ by simp [ZX, TauCeti.realPart_tmul]
  have h2 : (fun y ↦ TauCeti.realPart _ (ZY y)) = Y :=
    funext fun y ↦ by simp [ZY, TauCeti.realPart_tmul]
  have h3 : (fun y ↦ TauCeti.imaginaryPart _ (ZX y)) = -(fun y ↦ S.φ y (X y)) :=
    funext fun y ↦ by simp [ZX, TauCeti.imaginaryPart_tmul]
  have h4 : (fun y ↦ TauCeti.imaginaryPart _ (ZY y)) = -(fun y ↦ S.φ y (Y y)) :=
    funext fun y ↦ by simp [ZY, TauCeti.imaginaryPart_tmul]
  have hre : TauCeti.realPart _ br =
      mlieBracket I X Y x - mlieBracket I (fun y ↦ S.φ y (X y)) (fun y ↦ S.φ y (Y y)) x := by
    dsimp only [br]
    rw [realPart_complexMlieBracket, h1, h2, h3, h4, VectorField.mlieBracket_neg_left,
      VectorField.mlieBracket_neg_right, neg_neg]
  have him : TauCeti.imaginaryPart _ br =
      -(mlieBracket I X (fun y ↦ S.φ y (Y y)) x + mlieBracket I (fun y ↦ S.φ y (X y)) Y x) := by
    dsimp only [br]
    rw [imaginaryPart_complexMlieBracket, h1, h2, h3, h4, VectorField.mlieBracket_neg_right,
      VectorField.mlieBracket_neg_left]
    abel
  have h2d : S.twoDEta X Y x = -S.η x (mlieBracket I X Y x) := by
    simp only [S.twoDEta_def,
      show (fun y ↦ S.η y (Y y)) = fun _ ↦ (0 : ℝ) from funext hYker,
      show (fun y ↦ S.η y (X y)) = fun _ ↦ (0 : ℝ) from funext hXker,
      mvfderiv_const, zero_apply, sub_zero, zero_sub]
  rw [S.normalityTensor_def, S.nijenhuisTorsion_def, h2d, hre, him]
  simp only [map_add, map_neg, map_sub, S.φ_apply_φ, sub_smul]
  module

private theorem normalityTensor_smul_left (S : AlmostContactMetricStructure I M)
    {X Y : Π x : M, TangentSpace I x} (hX : ContMDiff I I.tangent ∞ (T% X))
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (x : M) :
    S.normalityTensor (f • X) Y x = f x • S.normalityTensor X Y x := by
  have hXm : MDifferentiableAt I I.tangent (T% X) x :=
    (hX.contMDiffAt (x := x)).mdifferentiableAt (by simp)
  have hφXm : MDifferentiableAt I I.tangent (T% fun y ↦ S.φ y (X y)) x :=
    ((contMDiff_phi_apply S hX).contMDiffAt (x := x)).mdifferentiableAt (by simp)
  have hfm : MDifferentiableAt I 𝓘(ℝ) f x :=
    (hf.contMDiffAt (x := x)).mdifferentiableAt (by simp)
  have hηX : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ S.η y (X y)) := S.contMDiff_η_apply hX
  have h1 : (fun y ↦ S.φ y ((f • X) y)) = f • fun y ↦ S.φ y (X y) :=
    funext fun y ↦ map_smul _ _ _
  have h2 : (fun y ↦ S.η y ((f • X) y)) = f * fun y ↦ S.η y (X y) :=
    funext fun y ↦ by simp
  rw [S.normalityTensor_def, S.normalityTensor_def, S.nijenhuisTorsion_def, S.nijenhuisTorsion_def,
    S.twoDEta_def, S.twoDEta_def, h1, h2]
  rw [VectorField.mlieBracket_smul_left hfm hφXm, VectorField.mlieBracket_smul_left hfm hXm,
    VectorField.mlieBracket_smul_left hfm hφXm, VectorField.mlieBracket_smul_left hfm hXm]
  have hd_mul := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L (Y x))
    (mvfderiv_mul (I := I) (x := x) hfm ((hηX.contMDiffAt (x := x)).mdifferentiableAt (by simp)))
  simp only [add_apply, smul_apply, smul_eq_mul] at hd_mul
  rw [hd_mul, show (f • X) x = f x • X x from rfl]
  simp only [map_add, map_smul, smul_eq_mul, S.φ_apply_φ, smul_add, smul_sub, smul_neg,
    smul_smul, add_smul, sub_smul]
  module

omit [FiniteDimensional ℝ E] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem normalityTensor_swap (S : AlmostContactMetricStructure I M)
    (X Y : Π x : M, TangentSpace I x) (x : M) :
    S.normalityTensor Y X x = -S.normalityTensor X Y x := by
  rw [S.normalityTensor_def, S.normalityTensor_def, S.nijenhuisTorsion_def, S.nijenhuisTorsion_def,
    S.twoDEta_def, S.twoDEta_def,
    VectorField.mlieBracket_swap_apply (V := fun y ↦ S.φ y (Y y)) (W := fun y ↦ S.φ y (X y))
      (x := x),
    VectorField.mlieBracket_swap_apply (V := Y) (W := X) (x := x),
    VectorField.mlieBracket_swap_apply (V := fun y ↦ S.φ y (Y y)) (W := X) (x := x),
    VectorField.mlieBracket_swap_apply (V := Y) (W := fun y ↦ S.φ y (X y)) (x := x)]
  simp only [map_neg]
  module

private theorem normalityTensor_add_left (S : AlmostContactMetricStructure I M)
    {X₁ X₂ Y : Π x : M, TangentSpace I x}
    (hX₁ : ContMDiff I I.tangent ∞ (T% X₁)) (hX₂ : ContMDiff I I.tangent ∞ (T% X₂)) (x : M) :
    S.normalityTensor (X₁ + X₂) Y x = S.normalityTensor X₁ Y x + S.normalityTensor X₂ Y x := by
  have h1 : (fun y ↦ S.φ y ((X₁ + X₂) y)) = (fun y ↦ S.φ y (X₁ y)) + (fun y ↦ S.φ y (X₂ y)) :=
    funext fun y ↦ map_add _ _ _
  have h2 : (fun y ↦ S.η y ((X₁ + X₂) y)) = (fun y ↦ S.η y (X₁ y)) + (fun y ↦ S.η y (X₂ y)) :=
    funext fun y ↦ map_add _ _ _
  rw [S.normalityTensor_def, S.normalityTensor_def, S.normalityTensor_def,
    S.nijenhuisTorsion_def, S.nijenhuisTorsion_def, S.nijenhuisTorsion_def,
    S.twoDEta_def, S.twoDEta_def, S.twoDEta_def, h1, h2]
  rw [VectorField.mlieBracket_add_left
      ((contMDiff_phi_apply S hX₁).contMDiffAt (x := x) |>.mdifferentiableAt (by simp))
      ((contMDiff_phi_apply S hX₂).contMDiffAt (x := x) |>.mdifferentiableAt (by simp)),
    VectorField.mlieBracket_add_left
      ((hX₁.contMDiffAt (x := x)).mdifferentiableAt (by simp))
      ((hX₂.contMDiffAt (x := x)).mdifferentiableAt (by simp)),
    VectorField.mlieBracket_add_left
      ((contMDiff_phi_apply S hX₁).contMDiffAt (x := x) |>.mdifferentiableAt (by simp))
      ((contMDiff_phi_apply S hX₂).contMDiffAt (x := x) |>.mdifferentiableAt (by simp)),
    VectorField.mlieBracket_add_left
      ((hX₁.contMDiffAt (x := x)).mdifferentiableAt (by simp))
      ((hX₂.contMDiffAt (x := x)).mdifferentiableAt (by simp))]
  have hd_add := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L (Y x))
    (mvfderiv_add
      (((S.contMDiff_η_apply hX₁).contMDiffAt (x := x)).mdifferentiableAt (by simp))
      (((S.contMDiff_η_apply hX₂).contMDiffAt (x := x)).mdifferentiableAt (by simp)))
  simp only [add_apply, Pi.add_apply, map_add] at hd_add ⊢
  rw [hd_add]
  module

omit [FiniteDimensional ℝ E] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem normalityTensor_self (S : AlmostContactMetricStructure I M)
    (X : Π x : M, TangentSpace I x) (x : M) :
    S.normalityTensor X X x = 0 := by
  have h := normalityTensor_swap S X X x
  have h2 := congrArg (· + S.normalityTensor X X x) h
  rw [neg_add_cancel, ← two_smul ℝ] at h2
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

end LieDerivPhiAndFormulaStar

section ComplexBracketHelpers

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

private theorem complexMlieBracket_real_smul_left'
    {Z₁ W : Π x : M, ℂ ⊗[ℝ] TangentSpace I x} {f : M → ℝ} {x : M} (hf : MDiffAt f x)
    (hre₁ : MDiffAt (T% fun y ↦ TauCeti.realPart (TangentSpace I y) (Z₁ y)) x)
    (him₁ : MDiffAt (T% fun y ↦ TauCeti.imaginaryPart (TangentSpace I y) (Z₁ y)) x) :
    complexMlieBracket I (fun y ↦ (f y : ℂ) • Z₁ y) W x =
      (f x : ℂ) • complexMlieBracket I Z₁ W x -
        ((mvfderiv I f x (TauCeti.realPart (TangentSpace I x) (W x)) : ℂ) +
          Complex.I *
            (mvfderiv I f x (TauCeti.imaginaryPart (TangentSpace I x) (W x)) : ℂ)) • Z₁ x := by
  have hre : (fun y ↦ TauCeti.realPart (TangentSpace I y) ((f y : ℂ) • Z₁ y)) =
      f • fun y ↦ TauCeti.realPart (TangentSpace I y) (Z₁ y) :=
    funext fun y ↦ by rw [Complex.coe_smul, map_smul]; rfl
  have him : (fun y ↦ TauCeti.imaginaryPart (TangentSpace I y) ((f y : ℂ) • Z₁ y)) =
      f • fun y ↦ TauCeti.imaginaryPart (TangentSpace I y) (Z₁ y) :=
    funext fun y ↦ by rw [Complex.coe_smul, map_smul]; rfl
  have hre_c (a b : ℝ) : ((a : ℂ) + Complex.I * (b : ℂ)).re = a := by simp
  have him_c (a b : ℝ) : ((a : ℂ) + Complex.I * (b : ℂ)).im = b := by simp
  apply TauCeti.complexification_ext
  · rw [TauCeti.realPart_complexMlieBracket, hre, him,
      VectorField.mlieBracket_smul_left hf hre₁, VectorField.mlieBracket_smul_left hf him₁]
    simp only [map_sub, TauCeti.realPart_smul, Complex.ofReal_re, Complex.ofReal_im, hre_c,
      him_c, zero_smul, sub_zero, TauCeti.realPart_complexMlieBracket]
    module
  · rw [TauCeti.imaginaryPart_complexMlieBracket, hre, him,
      VectorField.mlieBracket_smul_left hf hre₁, VectorField.mlieBracket_smul_left hf him₁]
    simp only [map_sub, TauCeti.imaginaryPart_smul, Complex.ofReal_re, Complex.ofReal_im, hre_c,
      him_c, zero_smul, TauCeti.imaginaryPart_complexMlieBracket]
    module

private theorem complexMlieBracket_real_smul_right'
    {Z W₁ : Π x : M, ℂ ⊗[ℝ] TangentSpace I x} {g : M → ℝ} {x : M} (hg : MDiffAt g x)
    (hre₁ : MDiffAt (T% fun y ↦ TauCeti.realPart (TangentSpace I y) (W₁ y)) x)
    (him₁ : MDiffAt (T% fun y ↦ TauCeti.imaginaryPart (TangentSpace I y) (W₁ y)) x) :
    complexMlieBracket I Z (fun y ↦ (g y : ℂ) • W₁ y) x =
      (g x : ℂ) • complexMlieBracket I Z W₁ x +
        ((mvfderiv I g x (TauCeti.realPart (TangentSpace I x) (Z x)) : ℂ) +
          Complex.I *
            (mvfderiv I g x (TauCeti.imaginaryPart (TangentSpace I x) (Z x)) : ℂ)) • W₁ x := by
  rw [TauCeti.complexMlieBracket_swap_apply, complexMlieBracket_real_smul_left' hg hre₁ him₁,
    TauCeti.complexMlieBracket_swap_apply (Z := W₁) (W := Z) (x := x)]
  module

private theorem complexMlieBracket_sum_left' {ι : Type*} (s : Finset ι)
    (F : ι → Π y : M, ℂ ⊗[ℝ] TangentSpace I y) (W : Π y : M, ℂ ⊗[ℝ] TangentSpace I y) {x : M}
    (hF : ∀ i ∈ s,
      MDiffAt (T% fun y ↦ TauCeti.realPart (TangentSpace I y) (F i y)) x ∧
        MDiffAt (T% fun y ↦ TauCeti.imaginaryPart (TangentSpace I y) (F i y)) x) :
    complexMlieBracket I (fun y ↦ ∑ i ∈ s, F i y) W x =
      ∑ i ∈ s, complexMlieBracket I (F i) W x := by
  classical
  have hsum_md (G : ι → Π y : M, TangentSpace I y) (t : Finset ι)
      (hG : ∀ i ∈ t, MDiffAt (T% (G i)) x) : MDiffAt (T% fun y ↦ ∑ i ∈ t, G i y) x := by
    induction t using Finset.induction with
    | empty =>
      have h0 : ContMDiff I I.tangent ∞
          (fun y ↦ TotalSpace.mk' E (E := TangentSpace I) y (0 : TangentSpace I y)) :=
        contMDiff_zeroSection ℝ (IB := I) (fun y : M ↦ TangentSpace I y)
      simpa [Finset.sum_empty] using (h0.contMDiffAt (x := x)).mdifferentiableAt (by simp)
    | @insert a t ha ih =>
      have hfn : (T% fun y ↦ ∑ i ∈ insert a t, G i y) = (T% fun y ↦ G a y + ∑ i ∈ t, G i y) :=
        funext fun y ↦ congrArg (TotalSpace.mk' E y) (Finset.sum_insert ha)
      rw [hfn]
      exact mdifferentiableAt_add_section (hG a (Finset.mem_insert_self a t))
        (ih fun i hi ↦ hG i (Finset.mem_insert_of_mem hi))
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    apply TauCeti.complexification_ext <;>
      simp [TauCeti.realPart_complexMlieBracket, TauCeti.imaginaryPart_complexMlieBracket,
        show (fun _ : M ↦ (0 : TangentSpace I _)) = 0 from rfl]
  | @insert a s ha ih =>
    have ha' := hF a (Finset.mem_insert_self a s)
    have hre_md : MDiffAt (T% fun y ↦ TauCeti.realPart (TangentSpace I y) (∑ i ∈ s, F i y)) x := by
      have hfn : (T% fun y ↦ TauCeti.realPart (TangentSpace I y) (∑ i ∈ s, F i y)) =
          (T% fun y ↦ ∑ i ∈ s, TauCeti.realPart (TangentSpace I y) (F i y)) :=
        funext fun y ↦
          congrArg (TotalSpace.mk' E y) (map_sum (TauCeti.realPart (TangentSpace I y)) _ _)
      rw [hfn]
      exact hsum_md (fun i y ↦ TauCeti.realPart (TangentSpace I y) (F i y)) s
        (fun i hi ↦ (hF i (Finset.mem_insert_of_mem hi)).1)
    have him_md :
        MDiffAt (T% fun y ↦ TauCeti.imaginaryPart (TangentSpace I y) (∑ i ∈ s, F i y)) x := by
      have hfn : (T% fun y ↦ TauCeti.imaginaryPart (TangentSpace I y) (∑ i ∈ s, F i y)) =
          (T% fun y ↦ ∑ i ∈ s, TauCeti.imaginaryPart (TangentSpace I y) (F i y)) :=
        funext fun y ↦
          congrArg (TotalSpace.mk' E y) (map_sum (TauCeti.imaginaryPart (TangentSpace I y)) _ _)
      rw [hfn]
      exact hsum_md (fun i y ↦ TauCeti.imaginaryPart (TangentSpace I y) (F i y)) s
        (fun i hi ↦ (hF i (Finset.mem_insert_of_mem hi)).2)
    rw [show (fun y ↦ ∑ i ∈ insert a s, F i y) = F a + (fun y ↦ ∑ i ∈ s, F i y) from
        funext fun y ↦ Finset.sum_insert ha,
      TauCeti.complexMlieBracket_add_left (I := I) (W := W) (x := x) ha'.1 ha'.2 hre_md him_md,
      ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

private theorem complexMlieBracket_sum_right' {ι : Type*} (s : Finset ι)
    (Z : Π y : M, ℂ ⊗[ℝ] TangentSpace I y) (G : ι → Π y : M, ℂ ⊗[ℝ] TangentSpace I y) {x : M}
    (hG : ∀ j ∈ s,
      MDiffAt (T% fun y ↦ TauCeti.realPart (TangentSpace I y) (G j y)) x ∧
        MDiffAt (T% fun y ↦ TauCeti.imaginaryPart (TangentSpace I y) (G j y)) x) :
    complexMlieBracket I Z (fun y ↦ ∑ j ∈ s, G j y) x =
      ∑ j ∈ s, complexMlieBracket I Z (G j) x := by
  rw [TauCeti.complexMlieBracket_swap_apply, complexMlieBracket_sum_left' s G Z hG,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ ↦
    (TauCeti.complexMlieBracket_swap_apply (Z := Z) (W := G j) x).symm

end ComplexBracketHelpers

section LocalFrameInvolutivity

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Local-frame criterion for involutivity of `D^{(1,0)}` (`main.tex` line 131): if the complex
Lie bracket `[X - i φ X, Y - i φ Y]` lies in `D^{(1,0)}` for all smooth vector fields `X, Y` in
`ker η`, then `D^{(1,0)}` is an involutive complex distribution over all local `MDiff[U]`
sections. -/
theorem isInvolutiveComplexDistribution_dOneZero_of_bracket_mem [T2Space M]
    (S : AlmostContactMetricStructure I M)
    (hmem : ∀ ⦃X Y : Π y : M, TangentSpace I y⦄,
      ContMDiff I I.tangent ∞ (T% X) → ContMDiff I I.tangent ∞ (T% Y) →
      (∀ y, S.η y (X y) = 0) → (∀ y, S.η y (Y y) = 0) →
      ∀ x, complexMlieBracket I
          (fun y ↦ (1 : ℂ) ⊗ₜ[ℝ] X y - Complex.I ⊗ₜ[ℝ] S.φ y (X y))
          (fun y ↦ (1 : ℂ) ⊗ₜ[ℝ] Y y - Complex.I ⊗ₜ[ℝ] S.φ y (Y y)) x ∈
        (toSmoothAlmostContact S).dOneZero x) :
    IsInvolutiveComplexDistribution I (toSmoothAlmostContact S).dOneZero := by
  rw [isInvolutiveComplexDistribution_iff]
  intro U hU Z W hZre _ hWre _ hZD hWD x hxU
  let e := trivializationAt E (TangentSpace I) x
  let b := Module.finBasis ℝ E
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x
  obtain ⟨F, hF, hFeq⟩ := e.exists_contMDiff_eventuallyEq_localFrame (I := I) b hx
  let E₀ : Fin (Module.finrank ℝ E) → Π y : M, TangentSpace I y :=
    fun i y ↦ F i y - S.η y (F i y) • S.ξ y
  have hE₀ : ∀ i, ContMDiff I I.tangent ∞ (T% (E₀ i)) := fun i ↦
    (hF i).sub_section ((S.contMDiff_η_apply (hF i)).smul_section S.contMDiff_ξ)
  have hηE₀ : ∀ i y, S.η y (E₀ i y) = 0 := fun i y ↦ by simp [E₀, S.η_ξ]
  let Zb : Fin (Module.finrank ℝ E) → Π y : M, ℂ ⊗[ℝ] TangentSpace I y :=
    fun i y ↦ (1 : ℂ) ⊗ₜ[ℝ] E₀ i y - Complex.I ⊗ₜ[ℝ] S.φ y (E₀ i y)
  have hZb_reg : ∀ i,
      MDiffAt (T% fun y ↦ TauCeti.realPart (TangentSpace I y) (Zb i y)) x ∧
        MDiffAt (T% fun y ↦ TauCeti.imaginaryPart (TangentSpace I y) (Zb i y)) x := fun i ↦
    ⟨((hE₀ i).contMDiffAt (x := x) |>.mdifferentiableAt (by simp)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦
          congrArg (TotalSpace.mk' E y) (by simp [Zb, TauCeti.realPart_tmul])),
     (((contMDiff_phi_apply S (hE₀ i)).neg_section.contMDiffAt (x := x)).mdifferentiableAt
        (by simp)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦
          congrArg (TotalSpace.mk' E y) (by simp [Zb, TauCeti.imaginaryPart_tmul]))⟩
  have hZb_mem : ∀ i y, Zb i y ∈ (toSmoothAlmostContact S).dOneZero y := fun i y ↦
    (SmoothAlmostContactStructure.mem_dOneZero_iff_exists _ _ _).mpr
      ⟨E₀ i y, by simpa [toSmoothAlmostContact_η] using hηE₀ i y,
        by simp [Zb, toSmoothAlmostContact_φ, S.φ_def]⟩
  have hEv (V : Π y : M, ℂ ⊗[ℝ] TangentSpace I y)
      (hVD : ∀ y ∈ U, V y ∈ (toSmoothAlmostContact S).dOneZero y) :
      ∀ᶠ y in 𝓝 x, V y =
        ∑ i, (e.localFrameCoeff I b i y (TauCeti.realPart (TangentSpace I y) (V y)) : ℂ) •
          Zb i y := by
    filter_upwards [hU.mem_nhds hxU, e.open_baseSet.mem_nhds hx, Filter.eventually_all.mpr hFeq]
      with y hyU hyb hyF
    have hcmp := (mem_dOneZero_iff_components S y (V y)).mp (hVD y hyU)
    set X : TangentSpace I y := TauCeti.realPart (TangentSpace I y) (V y)
    have hXsum : X = ∑ i, e.localFrameCoeff I b i y X • F i y := by
      dsimp only [X]
      conv_lhs =>
        rw [e.eq_sum_localFrameCoeff_smul (I := I) (b := b)
          (s := fun z ↦ TauCeti.realPart (TangentSpace I z) (V z)) hyb]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hyF i]
    have hX₀ : X = ∑ i, e.localFrameCoeff I b i y X • E₀ i y := by
      have hηsum : ∑ i, (e.localFrameCoeff I b i y X * S.η y (F i y)) • S.ξ y = 0 := by
        rw [← Finset.sum_smul]
        have hcoeff : ∑ i, e.localFrameCoeff I b i y X * S.η y (F i y) = 0 := by
          rw [← hcmp.1]
          conv_rhs => rw [hXsum, map_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]
        rw [hcoeff, zero_smul]
      simp only [E₀, smul_sub, smul_smul, Finset.sum_sub_distrib, hηsum, sub_zero]
      exact hXsum
    have hφX : S.φ y X = ∑ i, e.localFrameCoeff I b i y X • S.φ y (E₀ i y) := by
      nth_rw 1 [hX₀]; rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ (S.φ y).map_smul _ _
    have hV_eq : V y = (1 : ℂ) ⊗ₜ[ℝ] X - Complex.I ⊗ₜ[ℝ] S.φ y X := by
      apply TauCeti.complexification_ext
      · simp [TauCeti.realPart_tmul, X]
      · simp [TauCeti.imaginaryPart_tmul, hcmp.2.2, X]
    rw [hV_eq]; nth_rw 1 [hφX]; nth_rw 1 [hX₀]
    simp only [Zb, smul_sub, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
      Finset.sum_sub_distrib, TensorProduct.tmul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun i _ ↦ by
        rw [← TensorProduct.smul_tmul, Complex.real_smul, mul_one]
    · exact Finset.sum_congr rfl fun i _ ↦ by rw [← TensorProduct.smul_tmul, Complex.real_smul]
  let f := fun i y ↦ e.localFrameCoeff I b i y (TauCeti.realPart (TangentSpace I y) (Z y))
  let g := fun i y ↦ e.localFrameCoeff I b i y (TauCeti.realPart (TangentSpace I y) (W y))
  have hf (i) : MDiffAt (f i) x :=
    mdifferentiableAt_localFrameCoeff b hx ((hZre x hxU).mdifferentiableAt (hU.mem_nhds hxU)) i
  have hg (i) : MDiffAt (g i) x :=
    mdifferentiableAt_localFrameCoeff b hx ((hWre x hxU).mdifferentiableAt (hU.mem_nhds hxU)) i
  have hsc (c : Fin (Module.finrank ℝ E) → M → ℝ) (hc : ∀ i, MDiffAt (c i) x)
      (i : Fin (Module.finrank ℝ E)) (_ : i ∈ Finset.univ) :
      MDiffAt (T% fun y ↦ TauCeti.realPart (TangentSpace I y) ((c i y : ℂ) • Zb i y)) x ∧
        MDiffAt (T% fun y ↦ TauCeti.imaginaryPart (TangentSpace I y) ((c i y : ℂ) • Zb i y)) x :=
    ⟨((hc i).smul_section (hZb_reg i).1).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ TotalSpace.ext rfl (heq_of_eq (by
          dsimp only; rw [Complex.coe_smul, map_smul]; rfl))),
     ((hc i).smul_section (hZb_reg i).2).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ TotalSpace.ext rfl (heq_of_eq (by
          dsimp only; rw [Complex.coe_smul, map_smul]; rfl)))⟩
  rw [TauCeti.complexMlieBracket_congr (hEv Z hZD) (hEv W hWD)]
  change complexMlieBracket I (fun y ↦ ∑ i, (f i y : ℂ) • Zb i y)
    (fun y ↦ ∑ j, (g j y : ℂ) • Zb j y) x ∈ (toSmoothAlmostContact S).dOneZero x
  rw [complexMlieBracket_sum_left' Finset.univ _ _ (hsc f hf)]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  rw [complexMlieBracket_sum_right' Finset.univ _ _ (hsc g hg)]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  rw [complexMlieBracket_real_smul_left' (hf i) (hZb_reg i).1 (hZb_reg i).2]
  refine Submodule.sub_mem _ (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ (hZb_mem i x))
  rw [complexMlieBracket_real_smul_right' (hg j) (hZb_reg j).1 (hZb_reg j).2]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (hmem (hE₀ i) (hE₀ j) (hηE₀ i) (hηE₀ j) x))
    (Submodule.smul_mem _ _ (hZb_mem j x))

end LocalFrameInvolutivity

section LieDerivPhiAndFormulaStarConclusion

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **Formula `(*)`** (`main.tex` line 130): a contact metric structure `S` is normal if and only if
`[ξ, D^{(1,0)}] ⊆ D^{(1,0)}` and `D^{(1,0)}` is involutive
(`[D^{(1,0)}, D^{(1,0)}] ⊆ D^{(1,0)}`). -/
theorem isNormal_iff_bracket_ξ_and_dOneZero [T2Space M]
    {S : AlmostContactMetricStructure I M} (hS : S.IsContactMetric) :
    S.IsNormal ↔
      (∀ ⦃Z : Π x : M, ℂ ⊗[ℝ] TangentSpace I x⦄,
        ContMDiff I I.tangent ∞ (T% fun x ↦ TauCeti.realPart _ (Z x)) →
        ContMDiff I I.tangent ∞ (T% fun x ↦ TauCeti.imaginaryPart _ (Z x)) →
        (∀ x, Z x ∈ (toSmoothAlmostContact S).dOneZero x) →
        ∀ x, complexMlieBracket I (fun y ↦ (1 : ℂ) ⊗ₜ[ℝ] S.ξ y) Z x ∈
          (toSmoothAlmostContact S).dOneZero x) ∧
      IsInvolutiveComplexDistribution I (toSmoothAlmostContact S).dOneZero := by
  constructor
  · intro hN
    have hSas : S.IsSasakian := S.isSasakian_iff.mpr ⟨hS, hN⟩
    refine ⟨(lieDerivPhi_eq_zero_iff_bracket_ξ_dOneZero hS).mp
      ((isKContact_iff_lieDerivPhi_eq_zero hS).mp hSas.isKContact), ?_⟩
    refine isInvolutiveComplexDistribution_dOneZero_of_bracket_mem S
      fun X Y hX hY hXker hYker p ↦ ?_
    let ZX : Π y : M, ℂ ⊗[ℝ] TangentSpace I y :=
      fun y ↦ (1 : ℂ) ⊗ₜ[ℝ] X y - Complex.I ⊗ₜ[ℝ] S.φ y (X y)
    let ZY : Π y : M, ℂ ⊗[ℝ] TangentSpace I y :=
      fun y ↦ (1 : ℂ) ⊗ₜ[ℝ] Y y - Complex.I ⊗ₜ[ℝ] S.φ y (Y y)
    have h1 : (fun y ↦ TauCeti.realPart _ (ZX y)) = X :=
      funext fun y ↦ by simp [ZX, TauCeti.realPart_tmul]
    have h2 : (fun y ↦ TauCeti.realPart _ (ZY y)) = Y :=
      funext fun y ↦ by simp [ZY, TauCeti.realPart_tmul]
    have h3 : (fun y ↦ TauCeti.imaginaryPart _ (ZX y)) = -(fun y ↦ S.φ y (X y)) :=
      funext fun y ↦ by simp [ZX, TauCeti.imaginaryPart_tmul]
    have h4 : (fun y ↦ TauCeti.imaginaryPart _ (ZY y)) = -(fun y ↦ S.φ y (Y y)) :=
      funext fun y ↦ by simp [ZY, TauCeti.imaginaryPart_tmul]
    have hη_br_eq {U₁ U₂ : Π y : M, TangentSpace I y}
        (hU₁ : ContMDiff I I.tangent ∞ (T% U₁)) (hU₂ : ContMDiff I I.tangent ∞ (T% U₂))
        (h1k : ∀ y, S.η y (U₁ y) = 0) (h2k : ∀ y, S.η y (U₂ y) = 0) :
        S.η p (mlieBracket I U₁ U₂ p) = -2 * ⟪U₁ p, S.φ p (U₂ p)⟫_ℝ := by
      have hde := (S.isContactMetric_iff_twoDEta.mp hS) hU₁ hU₂ p
      simp only [S.twoDEta_def, S.fundamentalForm_def,
        show (fun y ↦ S.η y (U₂ y)) = fun _ ↦ (0 : ℝ) from funext h2k,
        show (fun y ↦ S.η y (U₁ y)) = fun _ ↦ (0 : ℝ) from funext h1k,
        mvfderiv_const, zero_apply, sub_zero, zero_sub] at hde
      linarith
    have hη_re : S.η p (TauCeti.realPart _ (complexMlieBracket I ZX ZY p)) = 0 := by
      rw [realPart_complexMlieBracket, h1, h2, h3, h4, VectorField.mlieBracket_neg_left,
        VectorField.mlieBracket_neg_right, neg_neg, map_sub, hη_br_eq hX hY hXker hYker,
        hη_br_eq (contMDiff_phi_apply S hX) (contMDiff_phi_apply S hY)
          (fun y ↦ S.η_φ y (X y)) (fun y ↦ S.η_φ y (Y y)),
        S.inner_φ_φ', hXker p, zero_mul, sub_zero]
      ring
    have hη_im : S.η p (TauCeti.imaginaryPart _ (complexMlieBracket I ZX ZY p)) = 0 := by
      rw [imaginaryPart_complexMlieBracket, h1, h2, h3, h4, VectorField.mlieBracket_neg_right,
        VectorField.mlieBracket_neg_left, map_add, map_neg, map_neg,
        hη_br_eq hX (contMDiff_phi_apply S hY) hXker (fun y ↦ S.η_φ y (Y y)),
        hη_br_eq (contMDiff_phi_apply S hX) hY (fun y ↦ S.η_φ y (X y)) hYker,
        S.φ_apply_φ, hYker p, zero_smul, add_zero, inner_neg_right, S.inner_φ_φ',
        hXker p, zero_mul, sub_zero]
      ring
    rw [mem_dOneZero_iff_components]
    refine ⟨hη_re, hη_im, ?_⟩
    have hN0 := S.isNormal_iff.mp hN hX hY p
    have hker := normalityTensor_ker_ker hXker hYker p
    dsimp only at hker
    rw [S.normalityTensor_def, hN0, hη_re, zero_smul, sub_zero] at hker
    have hφ0 := congrArg (S.φ p) hker.symm
    rw [map_zero, S.φ_apply_φ, map_add, hη_im, S.η_φ, add_zero, zero_smul, add_zero] at hφ0
    exact eq_neg_of_add_eq_zero_right (neg_eq_zero.mp hφ0)
  · rintro ⟨hξbr, hinv⟩
    have hL := (lieDerivPhi_eq_zero_iff_bracket_ξ_dOneZero hS).mpr hξbr
    rw [S.isNormal_iff]
    intro X Y hX hY x
    let Xd : Π y : M, TangentSpace I y := fun y ↦ X y - S.η y (X y) • S.ξ y
    let Yd : Π y : M, TangentSpace I y := fun y ↦ Y y - S.η y (Y y) • S.ξ y
    have hξ_sm : ContMDiff I I.tangent ∞ (T% S.ξ) := S.contMDiff_ξ
    have hXd : ContMDiff I I.tangent ∞ (T% Xd) :=
      hX.sub_section ((S.contMDiff_η_apply hX).smul_section hξ_sm)
    have hYd : ContMDiff I I.tangent ∞ (T% Yd) :=
      hY.sub_section ((S.contMDiff_η_apply hY).smul_section hξ_sm)
    have hηX : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ S.η y (X y)) := S.contMDiff_η_apply hX
    have hηY : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ S.η y (Y y)) := S.contMDiff_η_apply hY
    have hXker : ∀ y, S.η y (Xd y) = 0 := fun y ↦ by simp [Xd, S.η_ξ]
    have hYker : ∀ y, S.η y (Yd y) = 0 := fun y ↦ by simp [Yd, S.η_ξ]
    have hN_ker : S.normalityTensor Xd Yd x = 0 := by
      let ZX : Π y : M, ℂ ⊗[ℝ] TangentSpace I y :=
        fun y ↦ (1 : ℂ) ⊗ₜ[ℝ] Xd y - Complex.I ⊗ₜ[ℝ] S.φ y (Xd y)
      let ZY : Π y : M, ℂ ⊗[ℝ] TangentSpace I y :=
        fun y ↦ (1 : ℂ) ⊗ₜ[ℝ] Yd y - Complex.I ⊗ₜ[ℝ] S.φ y (Yd y)
      have hmem := (isInvolutiveComplexDistribution_iff.mp hinv) isOpen_univ
        (Z := ZX) (W := ZY)
        ((hXd.mdifferentiable (by simp)).mdifferentiableOn.congr fun y _ ↦
          congrArg (TotalSpace.mk' E y) (by simp [ZX, TauCeti.realPart_tmul]))
        (((contMDiff_phi_apply S hXd).neg_section.mdifferentiable (by simp)).mdifferentiableOn
          |>.congr fun y _ ↦
            congrArg (TotalSpace.mk' E y) (by simp [ZX, TauCeti.imaginaryPart_tmul]))
        ((hYd.mdifferentiable (by simp)).mdifferentiableOn.congr fun y _ ↦
          congrArg (TotalSpace.mk' E y) (by simp [ZY, TauCeti.realPart_tmul]))
        (((contMDiff_phi_apply S hYd).neg_section.mdifferentiable (by simp)).mdifferentiableOn
          |>.congr fun y _ ↦
            congrArg (TotalSpace.mk' E y) (by simp [ZY, TauCeti.imaginaryPart_tmul]))
        (fun y _ ↦ (SmoothAlmostContactStructure.mem_dOneZero_iff_exists _ _ _).mpr
          ⟨Xd y, by simpa [toSmoothAlmostContact_η] using hXker y,
            by simp [ZX, toSmoothAlmostContact_φ]⟩)
        (fun y _ ↦ (SmoothAlmostContactStructure.mem_dOneZero_iff_exists _ _ _).mpr
          ⟨Yd y, by simpa [toSmoothAlmostContact_η] using hYker y,
            by simp [ZY, toSmoothAlmostContact_φ]⟩)
        x (Set.mem_univ x)
      have hcmp := (mem_dOneZero_iff_components S x _).mp hmem
      have hk := normalityTensor_ker_ker hXker hYker x
      dsimp only at hk
      rw [hk, hcmp.1, zero_smul, sub_zero, hcmp.2.2, add_neg_cancel, map_zero]
    have hN_ξ {W : Π y : M, TangentSpace I y} (hW : ContMDiff I I.tangent ∞ (T% W)) :
        S.normalityTensor S.ξ W x = 0 := by
      rw [normalityTensor_ξ_left hS hW x, hL hW x, map_zero, neg_zero]
    have hX_eq : X = Xd + (fun y ↦ S.η y (X y)) • S.ξ := funext fun y ↦ by simp [Xd]
    have hY_eq : Y = Yd + (fun y ↦ S.η y (Y y)) • S.ξ := funext fun y ↦ by simp [Yd]
    have hN_right {U : Π y : M, TangentSpace I y} (hU : ContMDiff I I.tangent ∞ (T% U)) :
        S.normalityTensor U Y x = S.normalityTensor U Yd x := by
      rw [normalityTensor_swap, hY_eq,
        normalityTensor_add_left S hYd (hηY.smul_section hξ_sm) x,
        normalityTensor_smul_left S hξ_sm hηY x,
        hN_ξ hU, smul_zero, add_zero, normalityTensor_swap, neg_neg]
    rw [← S.normalityTensor_def, hN_right hX, hX_eq,
      normalityTensor_add_left S hXd (hηX.smul_section hξ_sm) x,
      normalityTensor_smul_left S hξ_sm hηX x, hN_ξ hYd, smul_zero, add_zero, hN_ker]

/-- **Sasakian splitting theorem** (`main.tex` line 130): a contact metric structure `S` is
Sasakian if and only if it is k-contact and its `(1,0)` contact subbundle `D^{(1,0)}` is
involutive. -/
theorem isSasakian_iff_isKContact_and_involutive_dOneZero [T2Space M]
    {S : AlmostContactMetricStructure I M} (hS : S.IsContactMetric) :
    S.IsSasakian ↔
      S.IsKContact ∧ IsInvolutiveComplexDistribution I (toSmoothAlmostContact S).dOneZero := by
  rw [S.isSasakian_iff, and_iff_right hS, isNormal_iff_bracket_ξ_and_dOneZero hS,
    ← lieDerivPhi_eq_zero_iff_bracket_ξ_dOneZero hS, ← isKContact_iff_lieDerivPhi_eq_zero hS]

end LieDerivPhiAndFormulaStarConclusion

section CRAndDiscrepancy1

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- **Section 2 CR-to-contact-metric bridge** (`main.tex` lines 155--160): every strictly
pseudoconvex smooth CR manifold `(M, CR, η)` carries a canonical Tanaka--Webster contact metric
structure `(φ, ξ, η, g)`. -/
theorem cr_tanakaWebster_isContactMetric
    (CR : SmoothCRStructure I M) {η : SmoothForm I M ℝ 1}
    (hsp : IsStrictlyPseudoconvexForm η CR.toAlmostCRStructure) :
    let _ := CR.toRiemannianMetric hsp
    (CR.toAlmostContactMetric hsp).IsContactMetric :=
  CR.isContactMetric_toAlmostContactMetric hsp

/-- **Source Discrepancy 1 (general form)** (`main.tex` lines 160 and 326): for every contact form
`η` on a manifold `M`, the flat map `v ↦ dη(v, ·)` of `dη` is **never** bijective at any point
`x ∈ M`, because the Reeb vector field `ξ(x) ≠ 0` lies in `ker((dη)♭_x)`. In particular `(dη)⁻¹`
does not exist on `TM`. -/
theorem contactForm_mextDeriv_not_bijective {η : SmoothForm I M ℝ 1} (hη : η.IsContactForm)
    (x : M) : ¬ Function.Bijective (SmoothTwoForm.flat (mextDerivₗ I 1 η) x) :=
  not_bijective_flat_mextDeriv hη x

/-- **Source Discrepancy 1 (symplectic form)** (`main.tex` lines 160 and 326): for every contact
form `η` on a nonempty manifold `M`, `dη` is never a symplectic `2`-form. -/
theorem contactForm_mextDeriv_not_isSymplectic [Nonempty M] {η : SmoothForm I M ℝ 1}
    (hη : η.IsContactForm) : ¬ SmoothTwoForm.IsSymplectic (mextDerivₗ I 1 η) :=
  not_isSymplectic_mextDeriv hη

/-- **Source Discrepancy 1 (concrete Heisenberg witness)**: the strictly pseudoconvex Heisenberg CR
manifold `(ℝ³, heisenbergCRStructure, dz - x dy)` has non-invertible `dη` at every point. -/
theorem heisenberg_mextDeriv_not_bijective (p : ℝ × ℝ × ℝ) :
    ¬ Function.Bijective
        (SmoothTwoForm.flat (mextDerivₗ 𝓘(ℝ, ℝ × ℝ × ℝ) 1 heisenbergContactForm) p) :=
  not_bijective_flat_mextDeriv isStrictlyPseudoconvexForm_heisenberg.isContactForm p

end CRAndDiscrepancy1

end Papers.arxiv_2408_13835
