module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. B. Wiegmann, "Multivalued
   Wess-Zumino-Novikov Functional and Chiral Anomaly in Hydrodynamics", arXiv:2403.19909 (v1),
   https://arxiv.org/abs/2403.19909. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_19909.Thermodynamics
public import PaperLib.Geometry.Manifold.CartanCalculus
public import TauCeti.Geometry.Manifold.DifferentialForm.Smooth
public import TauCeti.Geometry.Manifold.DifferentialForm.VectorField
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Diffeomorphism Variations, Carter's Principle, and Perfect Fluid Action (`arXiv:2403.19909v1`)

Cartan calculus formulation of spacetime diffeomorphism variations, Carter's canonical variational
derivation of hydrodynamic Euler and Noether equations, and specialization to the perfect-fluid
pressure Hamiltonian from Sections 5 and 6 (`\la{268}`, `\la{267}`, `\la{25}`, `\la{28}`,
`\la{1111}`, `\la{341}`, `\la{Pressure}`, `\la{31}`).
-/

public section

namespace Papers.arxiv_2403_19909

open Filter Manifold MeasureTheory PaperLib Set TauCeti VectorField
open scoped ContDiff Manifold Topology

/-! ### Manifold diffeomorphism action and Cartan's magic formula (`\la{268}`, `\la{267}`) -/

section ManifoldCartan

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Lie derivative of a smooth scalar `S` as a `0`-form equals `ι_X (dS)` (`\la{268}`). -/
theorem scalar_lieDeriv_eq (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (S : C^∞⟮I, M; ℝ⟯) :
    SmoothForm.lieDeriv X (SmoothForm.ofFunction S) =
      (mextDerivₗ I 0 (SmoothForm.ofFunction S)).interior X :=
  SmoothForm.lieDeriv_zero_eq_interior_mextDeriv X (SmoothForm.ofFunction S)

/-- Pointwise evaluation of `L_X (ofFunction S)` recovers the derivation `X S` (`\la{268}`). -/
theorem scalar_lieDeriv_apply (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (S : C^∞⟮I, M; ℝ⟯) (x : M) (v : Fin 0 → TangentSpace I x) :
    (SmoothForm.lieDeriv X (SmoothForm.ofFunction S)).1 x v = vectorFieldDerivation X S x := by
  rw [scalar_lieDeriv_eq, SmoothForm.interior_apply, show v = ![] from Subsingleton.elim _ _,
    mextDerivₗ_zero_apply, SmoothForm.ofFunction_apply_zero,
    ContMDiffSection.vectorFieldDerivation_apply_apply]

/-- Pointwise evaluation of `L_X (ofFunction S)` in terms of `mfderiv` (`\la{268}`). -/
theorem scalar_lieDeriv_apply_mfderiv (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (S : C^∞⟮I, M; ℝ⟯) (x : M) (v : Fin 0 → TangentSpace I x) :
    (SmoothForm.lieDeriv X (SmoothForm.ofFunction S)).1 x v = mfderiv I 𝓘(ℝ, ℝ) S x (X x) := by
  rw [scalar_lieDeriv_apply, ContMDiffSection.vectorFieldDerivation_apply_apply,
    mvfderiv_apply_eq_mfderiv_apply]

/-- Cartan's magic formula on smooth one-forms: `L_X π = ι_X (dπ) + d (ι_X π)` (`\la{267}`). -/
theorem oneForm_cartan_formula (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (π : SmoothForm I M ℝ 1) :
    SmoothForm.lieDeriv X π = (mextDerivₗ I 1 π).interior X + mextDerivₗ I 0 (π.interior X) :=
  SmoothForm.lieDeriv_eq_interior_mextDeriv_add X π

/-- Bracket evaluation of the Lie derivative of a smooth one-form (`\la{267}`). -/
theorem oneForm_lieDeriv_apply_vectorField
    (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (π : SmoothForm I M ℝ 1) (x : M) :
    (SmoothForm.lieDeriv X π).1 x ![Y x] =
      mvfderiv I (fun y ↦ π.1 y ![Y y]) x (X x) - π.1 x ![mlieBracket I X Y x] :=
  SmoothForm.lieDeriv_apply_one X Y π x

/-- Cartan-magic pointwise evaluation `(L_X π)(Y) = dπ(X, Y) + Y(π(X))` (`\la{267}`). -/
theorem oneForm_lieDeriv_apply_cartan
    (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (π : SmoothForm I M ℝ 1) (x : M) :
    (SmoothForm.lieDeriv X π).1 x ![Y x] =
      (mextDerivₗ I 1 π).1 x ![X x, Y x] + mvfderiv I (fun y ↦ π.1 y ![X y]) x (Y x) := by
  rw [oneForm_cartan_formula, SmoothForm.add_toRoughForm, Pi.add_apply,
    ContinuousAlternatingMap.add_apply, SmoothForm.interior_apply, mextDerivₗ_zero_apply,
    show (fun y ↦ (π.interior X).1 y 0) = fun y ↦ π.1 y ![X y] from funext fun y ↦ by
      rw [SmoothForm.interior_apply]; congr 1; ext i; fin_cases i; rfl]

end ManifoldCartan

/-! ### Coordinate diffeomorphism variations on `Fin 4 → ℝ` (`\la{268}`, `\la{25}`) -/

section CoordinateVariations

/-- Coordinate Lie derivative of scalar `S` along `ε`: `δ_ε S = ε^μ ∂_μ S` (`\la{268}`). -/
noncomputable def scalarLieDeriv4 (ε : (Fin 4 → ℝ) → Fin 4 → ℝ) (S : (Fin 4 → ℝ) → ℝ)
    (x : Fin 4 → ℝ) : ℝ := ∑ μ : Fin 4, ε x μ * Dynamics.partialDeriv μ S x
theorem scalarLieDeriv4_def (ε : (Fin 4 → ℝ) → Fin 4 → ℝ) (S : (Fin 4 → ℝ) → ℝ) :
    scalarLieDeriv4 ε S = fun x ↦ ∑ μ : Fin 4, ε x μ * Dynamics.partialDeriv μ S x := by rfl
@[simp] theorem scalarLieDeriv4_apply (ε : (Fin 4 → ℝ) → Fin 4 → ℝ) (S : (Fin 4 → ℝ) → ℝ)
    (x : Fin 4 → ℝ) :
    scalarLieDeriv4 ε S x = ∑ μ : Fin 4, ε x μ * Dynamics.partialDeriv μ S x := by rfl

/-- Coordinate Lie derivative of a 4-covector field `π` along `ε`:
`δ_ε π_ν = ε^μ ∂_μ π_ν + π_μ ∂_ν ε^μ` (`\la{25}`). -/
noncomputable def covectorLieDeriv4 (ε π : (Fin 4 → ℝ) → Fin 4 → ℝ) (x : Fin 4 → ℝ)
    (ν : Fin 4) : ℝ := ∑ μ : Fin 4, (ε x μ * Dynamics.partialDeriv μ (fun y ↦ π y ν) x +
  π x μ * Dynamics.partialDeriv ν (fun y ↦ ε y μ) x)
theorem covectorLieDeriv4_def (ε π : (Fin 4 → ℝ) → Fin 4 → ℝ) : covectorLieDeriv4 ε π = fun x ν ↦
    ∑ μ : Fin 4, (ε x μ * Dynamics.partialDeriv μ (fun y ↦ π y ν) x +
      π x μ * Dynamics.partialDeriv ν (fun y ↦ ε y μ) x) := by rfl
@[simp] theorem covectorLieDeriv4_apply (ε π : (Fin 4 → ℝ) → Fin 4 → ℝ) (x : Fin 4 → ℝ)
    (ν : Fin 4) : covectorLieDeriv4 ε π x ν = ∑ μ : Fin 4, (ε x μ * Dynamics.partialDeriv μ
      (fun y ↦ π y ν) x + π x μ * Dynamics.partialDeriv ν (fun y ↦ ε y μ) x) := by rfl

/-- Coordinate Cartan magic formula: `δ_ε π_ν = ε^μ (∂_μ π_ν - ∂_ν π_μ) + ∂_ν (π_μ ε^μ)`
(`\la{25}` ↔ `\la{267}`). -/
theorem covectorLieDeriv4_eq_curl_add_grad {ε π : (Fin 4 → ℝ) → Fin 4 → ℝ} {x : Fin 4 → ℝ}
    (hπ : ∀ μ, DifferentiableAt ℝ (fun y ↦ π y μ) x)
    (hε : ∀ μ, DifferentiableAt ℝ (fun y ↦ ε y μ) x) (ν : Fin 4) :
    covectorLieDeriv4 ε π x ν = ∑ μ : Fin 4, ε x μ * curl4 π x μ ν +
      Dynamics.partialDeriv ν (fun y ↦ pair4 (π y) (ε y)) x := by
  rw [covectorLieDeriv4_apply]; simp_rw [pair4_def]
  rw [Dynamics.partialDeriv_finset_sum Finset.univ ν (fun μ _ ↦ (hπ μ).fun_mul (hε μ)),
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun μ _ ↦ by
    rw [curl4_apply, Dynamics.partialDeriv_mul ν (hπ μ) (hε μ)]; ring

/-- Smooth vector field on `Fin 4 → ℝ` associated to `ε : (Fin 4 → ℝ) → Fin 4 → ℝ`. -/
noncomputable def vecFieldOf4 (ε : (Fin 4 → ℝ) → Fin 4 → ℝ) (hε : ContDiff ℝ ∞ ε) :
    Cₛ^∞⟮𝓘(ℝ, Fin 4 → ℝ); Fin 4 → ℝ,
      (TangentSpace 𝓘(ℝ, Fin 4 → ℝ) : (Fin 4 → ℝ) → Type _)⟯ :=
  ⟨ε, contMDiff_vectorSpace_iff_contDiff.2 hε⟩
@[simp] theorem vecFieldOf4_apply (ε : (Fin 4 → ℝ) → Fin 4 → ℝ) (hε : ContDiff ℝ ∞ ε)
    (x : Fin 4 → ℝ) : NormedSpace.fromTangentSpace x (vecFieldOf4 ε hε x) = ε x := by rfl

/-- Constant coordinate basis vector field `∂_ν` on `Fin 4 → ℝ`. -/
noncomputable def coordVecField (ν : Fin 4) :
    Cₛ^∞⟮𝓘(ℝ, Fin 4 → ℝ); Fin 4 → ℝ,
      (TangentSpace 𝓘(ℝ, Fin 4 → ℝ) : (Fin 4 → ℝ) → Type _)⟯ :=
  vecFieldOf4 (fun _ ↦ Pi.single ν 1) contDiff_const
@[simp] theorem coordVecField_apply (ν : Fin 4) (x : Fin 4 → ℝ) :
    coordVecField ν x = (NormedSpace.fromTangentSpace x).symm (Pi.single ν 1) := by rfl

/-- Smooth 1-form on `Fin 4 → ℝ` associated to a smooth covector field `π`. -/
noncomputable def oneFormOf4 (π : (Fin 4 → ℝ) → Fin 4 → ℝ) (hπ : ContDiff ℝ ∞ π) :
    SmoothForm 𝓘(ℝ, Fin 4 → ℝ) (Fin 4 → ℝ) ℝ 1 :=
  let p := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ)
  let L := (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := Fin 4 → ℝ) (F := ℝ)
    (ι := Fin 1) 0).toContinuousLinearEquiv.toContinuousLinearMap ∘L ∑ μ, (p μ).smulRight (p μ)
  ⟨fun x ↦ L (π x),
    (TauCeti.isSmoothForm_modelSpace_iff.mpr (L.contDiff.comp hπ)).mem_smoothBundleForms⟩
@[simp] theorem oneFormOf4_apply (π : (Fin 4 → ℝ) → Fin 4 → ℝ) (hπ : ContDiff ℝ ∞ π)
    (x : Fin 4 → ℝ) (v : Fin 1 → TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    (oneFormOf4 π hπ).1 x v = pair4 (π x) (NormedSpace.fromTangentSpace x (v 0)) := by
  let p := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ)
  change (∑ μ : Fin 4, (p μ).smulRight (p μ) (π x)) (NormedSpace.fromTangentSpace x (v 0)) = _
  simp only [sum_apply, pair4_def, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, smul_apply, p]

private lemma mvfderiv_model_eq_sum (f : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ)
    (v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    mvfderiv 𝓘(ℝ, Fin 4 → ℝ) f x v =
      ∑ μ : Fin 4, NormedSpace.fromTangentSpace x v μ * Dynamics.partialDeriv μ f x := by
  rw [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    Dynamics.fderiv_apply_eq_dotProduct_grad, dotProduct]
  exact Finset.sum_congr rfl fun μ _ ↦ by rw [Dynamics.grad_apply]; ring

/-- On `Fin 4 → ℝ`, `SmoothForm.lieDeriv` on a `0`-form equals `scalarLieDeriv4` (`\la{268}`). -/
theorem smoothForm_scalar_lieDeriv_eq_scalarLieDeriv4
    (X : Cₛ^∞⟮𝓘(ℝ, Fin 4 → ℝ); Fin 4 → ℝ,
      (TangentSpace 𝓘(ℝ, Fin 4 → ℝ) : (Fin 4 → ℝ) → Type _)⟯)
    (S : C^∞⟮𝓘(ℝ, Fin 4 → ℝ), Fin 4 → ℝ; ℝ⟯) (x : Fin 4 → ℝ)
    (v : Fin 0 → TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    (SmoothForm.lieDeriv X (SmoothForm.ofFunction S)).1 x v =
      scalarLieDeriv4 (fun y ↦ NormedSpace.fromTangentSpace y (X y)) S x := by
  rw [scalar_lieDeriv_apply, ContMDiffSection.vectorFieldDerivation_apply_apply,
    mvfderiv_model_eq_sum, scalarLieDeriv4_apply]

/-- On `Fin 4 → ℝ`, `SmoothForm.lieDeriv` on a smooth 1-form evaluated on `Pi.single ν 1`
recovers `covectorLieDeriv4` (`\la{267}` ↔ `\la{25}`). -/
theorem smoothForm_oneForm_lieDeriv_apply_coord
    (X : Cₛ^∞⟮𝓘(ℝ, Fin 4 → ℝ); Fin 4 → ℝ,
      (TangentSpace 𝓘(ℝ, Fin 4 → ℝ) : (Fin 4 → ℝ) → Type _)⟯)
    (πForm : SmoothForm 𝓘(ℝ, Fin 4 → ℝ) (Fin 4 → ℝ) ℝ 1) (x : Fin 4 → ℝ) (ν : Fin 4) :
    (SmoothForm.lieDeriv X πForm).1 x ![(NormedSpace.fromTangentSpace x).symm (Pi.single ν 1)] =
      covectorLieDeriv4 (fun y ↦ NormedSpace.fromTangentSpace y (X y))
        (fun y μ ↦ πForm.1 y ![(NormedSpace.fromTangentSpace y).symm (Pi.single μ 1)]) x ν := by
  let Xv : (Fin 4 → ℝ) → Fin 4 → ℝ := fun y ↦ NormedSpace.fromTangentSpace y (X y)
  have h1 := oneForm_lieDeriv_apply_vectorField X (coordVecField ν) πForm x
  simp_rw [coordVecField_apply] at h1
  have hf_exp : fderiv ℝ Xv x (Pi.single ν 1) =
      ∑ μ : Fin 4, Dynamics.partialDeriv ν (fun y ↦ Xv y μ) x • Pi.single μ (1 : ℝ) := by
    have hXd := (TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt (E := Fin 4 → ℝ)).mp
      ((X.contMDiff.mdifferentiable (by norm_num)) x)
    ext i; simp only [Finset.sum_apply, Dynamics.partialDeriv_apply, Pi.smul_apply, smul_eq_mul,
      Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    exact (congrArg (fun L : (Fin 4 → ℝ) →L[ℝ] ℝ ↦ L (Pi.single ν 1))
      ((hasFDerivAt_apply (𝕜 := ℝ) i (Xv x)).comp x hXd.hasFDerivAt).fderiv).symm
  have hbr : mlieBracket 𝓘(ℝ, Fin 4 → ℝ) X (coordVecField ν) x =
      (NormedSpace.fromTangentSpace x).symm (-(fderiv ℝ Xv x (Pi.single ν 1))) :=
    VectorField.mlieBracket_const_right_model_space Xv (Pi.single ν 1) x
  rw [h1, mvfderiv_model_eq_sum, sub_eq_add_neg, hbr, map_neg, SmoothForm.apply_neg_vec,
    neg_neg, hf_exp, map_sum, ← SmoothForm.degreeOneEquiv_apply_apply_vec, map_sum,
    covectorLieDeriv4_apply, Finset.sum_add_distrib]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun μ _ ↦ ?_)
  rw [map_smul, map_smul, smul_eq_mul, SmoothForm.degreeOneEquiv_apply_apply_vec]; ring

/-- Coordinate component of `SmoothForm.lieDeriv (vecFieldOf4 ε hε) (oneFormOf4 π hπ)`
equals `covectorLieDeriv4 ε π` (`\la{25}`). -/
theorem covectorLieDeriv4_eq_smoothForm_lieDeriv
    {ε π : (Fin 4 → ℝ) → Fin 4 → ℝ} (hε : ContDiff ℝ ∞ ε) (hπ : ContDiff ℝ ∞ π)
    (x : Fin 4 → ℝ) (ν : Fin 4) : covectorLieDeriv4 ε π x ν =
      (SmoothForm.lieDeriv (vecFieldOf4 ε hε) (oneFormOf4 π hπ)).1 x
        ![(NormedSpace.fromTangentSpace x).symm (Pi.single ν 1)] := by
  rw [smoothForm_oneForm_lieDeriv_apply_coord]; simp only [vecFieldOf4_apply, oneFormOf4_apply,
    Matrix.cons_val_zero, ContinuousLinearEquiv.apply_symm_apply, pair4_def, Pi.single_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

end CoordinateVariations

/-! ### Carter's variational derivation `\la{28} → \la{1111}` (`main.tex:528-544`) -/

section CarterVariational

/-- Integrand of the diffeomorphism variation of the Hamilton functional:
`J^μ δ_ε π_μ + π_S δ_ε S` (`\la{28}`). -/
noncomputable def variationIntegrand (J π : (Fin 4 → ℝ) → Fin 4 → ℝ) (S πS : (Fin 4 → ℝ) → ℝ)
    (ε : (Fin 4 → ℝ) → Fin 4 → ℝ) (x : Fin 4 → ℝ) : ℝ :=
  pair4 (J x) (covectorLieDeriv4 ε π x) + πS x * scalarLieDeriv4 ε S x
theorem variationIntegrand_def (J π : (Fin 4 → ℝ) → Fin 4 → ℝ) (S πS : (Fin 4 → ℝ) → ℝ)
    (ε : (Fin 4 → ℝ) → Fin 4 → ℝ) : variationIntegrand J π S πS ε = fun x ↦
      pair4 (J x) (covectorLieDeriv4 ε π x) + πS x * scalarLieDeriv4 ε S x := by rfl
@[simp] theorem variationIntegrand_apply (J π : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (S πS : (Fin 4 → ℝ) → ℝ) (ε : (Fin 4 → ℝ) → Fin 4 → ℝ) (x : Fin 4 → ℝ) :
    variationIntegrand J π S πS ε x =
      pair4 (J x) (covectorLieDeriv4 ε π x) + πS x * scalarLieDeriv4 ε S x := by rfl

private lemma contDiff_comp_proj {n : WithTop ℕ∞} {v : (Fin 4 → ℝ) → Fin 4 → ℝ}
    (hv : ContDiff ℝ n v) (μ : Fin 4) : ContDiff ℝ n (fun y ↦ v y μ) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) μ).contDiff.comp hv
private lemma diffAt_vec {v : (Fin 4 → ℝ) → Fin 4 → ℝ} (hv : ContDiff ℝ 1 v)
    (x : Fin 4 → ℝ) (μ : Fin 4) : DifferentiableAt ℝ (fun y ↦ v y μ) x :=
  (contDiff_comp_proj hv μ).differentiable (by norm_num) x
private lemma partialDeriv_continuous_of_contDiff {f : (Fin 4 → ℝ) → ℝ} (hf : ContDiff ℝ 1 f)
    (ν : Fin 4) : Continuous (Dynamics.partialDeriv ν f) :=
  ((hf.continuous_fderiv (by norm_num)).clm_apply continuous_const).congr fun x ↦
    (Dynamics.partialDeriv_apply ν f x).symm
private lemma continuous_div4 {v : (Fin 4 → ℝ) → Fin 4 → ℝ} (hv : ContDiff ℝ 1 v) :
    Continuous (div4 v) :=
  (continuous_finsetSum Finset.univ fun μ _ ↦ partialDeriv_continuous_of_contDiff
    (contDiff_comp_proj hv μ) μ).congr fun x ↦ (div4_apply v x).symm
private lemma div4_eq_zero_of_notMem_tsupport {v : (Fin 4 → ℝ) → Fin 4 → ℝ} {y : Fin 4 → ℝ}
    (hy : y ∉ tsupport v) : div4 v y = 0 := by
  rw [div4_def, Dynamics.divergence_congr_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hy),
    Dynamics.divergence_zero]
private lemma hasCompactSupport_div4 {v : (Fin 4 → ℝ) → Fin 4 → ℝ} (hs : HasCompactSupport v) :
    HasCompactSupport (div4 v) := HasCompactSupport.of_support_subset_isCompact hs.isCompact
  fun _ hy ↦ by_contra fun hnot ↦ hy (div4_eq_zero_of_notMem_tsupport hnot)

/-- Pointwise integration-by-parts identity for Carter's diffeomorphism variation (`\la{28}`):
`J^ν δ_ε π_ν + π_S δ_ε S = ε^ν (π_S ∂_ν S - (J^μ Ω_{μν} + π_ν ∂_μ J^μ)) + ∂_ν ((π · ε) J^ν)`. -/
theorem variationIntegrand_eq_eulerLagrange_add_div4
    {J π : (Fin 4 → ℝ) → Fin 4 → ℝ} {S πS : (Fin 4 → ℝ) → ℝ}
    {ε : (Fin 4 → ℝ) → Fin 4 → ℝ} {x : Fin 4 → ℝ}
    (hJ : ∀ μ, DifferentiableAt ℝ (fun y ↦ J y μ) x)
    (hπ : ∀ μ, DifferentiableAt ℝ (fun y ↦ π y μ) x)
    (hε : ∀ μ, DifferentiableAt ℝ (fun y ↦ ε y μ) x) :
    variationIntegrand J π S πS ε x =
      ∑ ν : Fin 4, ε x ν * (πS x * Dynamics.partialDeriv ν S x -
        (∑ μ : Fin 4, J x μ * curl4 π x μ ν + π x ν * div4 J x)) +
      div4 (fun y ν ↦ pair4 (π y) (ε y) * J y ν) x := by
  have hpe : DifferentiableAt ℝ (fun y ↦ pair4 (π y) (ε y)) x := by
    simp_rw [pair4_def]; exact DifferentiableAt.fun_sum fun μ _ ↦ (hπ μ).fun_mul (hε μ)
  have hdiv : div4 (fun y ν ↦ pair4 (π y) (ε y) * J y ν) x = (∑ ν : Fin 4, J x ν *
      Dynamics.partialDeriv ν (fun y ↦ pair4 (π y) (ε y)) x) + pair4 (π x) (ε x) * div4 J x := by
    rw [div4_apply, div4_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun ν _ ↦ by rw [Dynamics.partialDeriv_mul ν hpe (hJ ν)]; ring
  have hcurl : (∑ ν : Fin 4, J x ν * ∑ μ : Fin 4, ε x μ * curl4 π x μ ν) =
      -∑ ν : Fin 4, ε x ν * ∑ μ : Fin 4, J x μ * curl4 π x μ ν := by
    simp only [Finset.mul_sum]; rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun ν _ ↦ by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun μ _ ↦ by rw [curl4_antisymm π x ν μ]; ring
  rw [variationIntegrand_apply, pair4_def]
  simp_rw [covectorLieDeriv4_eq_curl_add_grad hπ hε, mul_add]
  rw [Finset.sum_add_distrib, hcurl, hdiv]
  simp only [scalarLieDeriv4_apply, pair4_def, Finset.mul_sum, Finset.sum_mul, mul_sub, mul_add,
    Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp_rw [mul_left_comm (πS x) (ε x _), show ∀ ν, π x ν * ε x ν * div4 J x =
    ε x ν * (π x ν * div4 J x) from fun _ ↦ by ring]; ring

/-- Integral of `div4 v` vanishes for every compactly supported `C^1` 4-vector field `v`. -/
theorem integral_div4_eq_zero_of_hasCompactSupport {v : (Fin 4 → ℝ) → Fin 4 → ℝ}
    (hv : ContDiff ℝ 1 v) (hsupp : HasCompactSupport v) : ∫ x : Fin 4 → ℝ, div4 v x = 0 := by
  obtain ⟨R₀, hR₀⟩ := hsupp.isBounded.subset_ball (0 : Fin 4 → ℝ)
  let R := max R₀ 1; let a : Fin 4 → ℝ := fun _ ↦ -R; let b : Fin 4 → ℝ := fun _ ↦ R
  have hball := hR₀.trans (Metric.ball_subset_ball (le_max_left R₀ 1))
  have hle (x : Fin 4 → ℝ) (i : Fin 4) : |x i| ≤ ‖x‖ :=
    Real.norm_eq_abs (x i) ▸ norm_le_pi_norm x i
  have hout : ∀ x ∉ Icc a b, div4 v x = 0 := fun x hx ↦
    div4_eq_zero_of_notMem_tsupport fun ht ↦ hx <| by
      have hb i := (hle x i).trans (dist_zero_right x ▸ (Metric.mem_ball.mp (hball ht)).le)
      exact ⟨fun i ↦ neg_le_of_abs_le (hb i), fun i ↦ (le_abs_self _).trans (hb i)⟩
  have hsum : (fun x ↦ ∑ μ : Fin 4, fderiv ℝ (fun z ↦ v z μ) x (Pi.single μ 1)) = div4 v :=
    funext fun x ↦ by rw [div4_apply]; exact Finset.sum_congr rfl fun μ _ ↦
      (Dynamics.partialDeriv_apply μ (fun z ↦ v z μ) x).symm
  have hdiv := MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable' (n := 3) (E := ℝ)
    a b (fun _ ↦ by linarith [lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)])
    (fun μ y ↦ v y μ) (fun μ y ↦ fderiv ℝ (fun z ↦ v z μ) y) ∅ countable_empty
    (fun μ ↦ (contDiff_comp_proj hv μ).continuous.continuousOn)
    (fun x _ μ ↦ (diffAt_vec hv x μ).hasFDerivAt)
    (hsum ▸ continuous_div4 hv).continuousOn.integrableOn_Icc
  have hface (i : Fin 4) (s : ℝ) (hs : R ≤ |s|) y : v (Fin.insertNth i s y) i = 0 :=
    congrFun (image_eq_zero_of_notMem_tsupport fun ht ↦ by
      have hb := Metric.mem_ball.mp (hball ht); rw [dist_zero_right] at hb
      have hlt := (hle (Fin.insertNth i s y) i).trans_lt hb
      rw [Fin.insertNth_apply_same] at hlt; exact absurd hs (not_le_of_gt hlt)) i
  rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hout, ← hsum, hdiv]
  exact Finset.sum_eq_zero fun i _ ↦ by simp_rw [hface i (b i) (le_abs_self R),
    hface i (a i) ((abs_neg R).symm ▸ le_abs_self R), integral_zero, sub_self]

private lemma div4_variation_zero {π ε J : (Fin 4 → ℝ) → Fin 4 → ℝ} (hπ : ContDiff ℝ 1 π)
    (hε : ContDiff ℝ 1 ε) (hJ : ContDiff ℝ 1 J) (hs : HasCompactSupport ε) :
    Integrable (div4 fun y ν ↦ pair4 (π y) (ε y) * J y ν) ∧
      ∫ x, div4 (fun y ν ↦ pair4 (π y) (ε y) * J y ν) x = 0 :=
  let w : (Fin 4 → ℝ) → Fin 4 → ℝ := fun y ν ↦ pair4 (π y) (ε y) * J y ν
  have hp4 : ContDiff ℝ 1 (fun y ↦ pair4 (π y) (ε y)) := by
    simp_rw [pair4_def]
    exact ContDiff.sum fun μ _ ↦ (contDiff_comp_proj hπ μ).mul (contDiff_comp_proj hε μ)
  have hw_cd : ContDiff ℝ 1 w := contDiff_pi.mpr fun ν ↦ hp4.mul (contDiff_comp_proj hJ ν)
  have hw_supp : HasCompactSupport w := hs.mono fun y hy hεy ↦ hy <| funext fun ν ↦ by
    simp only [w, hεy, pair4_apply, mul_zero, add_zero, zero_mul, Pi.zero_apply]
  ⟨(continuous_div4 hw_cd).integrable_of_hasCompactSupport (hasCompactSupport_div4 hw_supp),
    integral_div4_eq_zero_of_hasCompactSupport hw_cd hw_supp⟩

/-- Fundamental lemma of the calculus of variations on `Fin 4 → ℝ`: a continuous `g` whose
product with every smooth compactly supported scalar function integrates to zero vanishes. -/
theorem eq_zero_of_integral_bump_mul_eq_zero {g : (Fin 4 → ℝ) → ℝ} (hg : Continuous g)
    (hint : ∀ φ : (Fin 4 → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∫ x, φ x * g x = 0) :
    ∀ x : Fin 4 → ℝ, g x = 0 := by
  intro x₀; by_contra hne
  wlog hgt : 0 < g x₀ generalizing g
  · exact this hg.neg (fun φ hφ hcs ↦ by simp only [Pi.neg_apply, mul_neg, integral_neg,
      hint φ hφ hcs, neg_zero]) (neg_ne_zero.mpr hne) (neg_pos.mpr ((not_lt.mp hgt).lt_of_ne hne))
  obtain ⟨φ, htsupp, hcs, hcd, hrange, hx₀⟩ := exists_contDiff_tsupport_subset
    (E := Fin 4 → ℝ) (n := (⊤ : ℕ∞)) ((isOpen_lt continuous_const hg).mem_nhds hgt)
  have hnn : 0 ≤ fun x ↦ φ x * g x := fun x ↦ by
    by_cases hx : x ∈ tsupport φ
    exacts [mul_nonneg (hrange (mem_range_self x)).1 (htsupp hx).le,
      by simp only [Pi.zero_apply, image_eq_zero_of_notMem_tsupport hx, zero_mul, le_refl]]
  have hpos : 0 < ∫ x, φ x * g x :=
    (hcd.continuous.fun_mul hg).integral_pos_of_hasCompactSupport_nonneg_ne_zero
      hcs.mul_right hnn (by rw [hx₀, one_mul]; exact hgt.ne')
  linarith [hint φ hcd hcs]

/-- **Carter's canonical fluid equation** (`\la{1111}`): vanishing diffeomorphism variation of `Λ`
under compactly supported `C^∞` `ε` gives `J^μ (∂_μ π_ν - ∂_ν π_μ) + π_ν ∂_μ J^μ = π_S ∂_ν S`. -/
theorem carter_equation_of_diffeo_invariance
    {J π : (Fin 4 → ℝ) → Fin 4 → ℝ} {S πS : (Fin 4 → ℝ) → ℝ}
    (hJ : ContDiff ℝ 1 J) (hπ : ContDiff ℝ 1 π) (hS : ContDiff ℝ 1 S) (hπS : Continuous πS)
    (hinv : ∀ ε : (Fin 4 → ℝ) → Fin 4 → ℝ, ContDiff ℝ ∞ ε → HasCompactSupport ε →
      ∫ x, variationIntegrand J π S πS ε x = 0) :
    ∀ (x : Fin 4 → ℝ) (ν : Fin 4),
      ∑ μ : Fin 4, J x μ * curl4 π x μ ν + π x ν * div4 J x =
        πS x * Dynamics.partialDeriv ν S x := by
  intro x₀ ν₀
  let E_ν : (Fin 4 → ℝ) → ℝ := fun x ↦ πS x * Dynamics.partialDeriv ν₀ S x -
    (∑ μ : Fin 4, J x μ * curl4 π x μ ν₀ + π x ν₀ * div4 J x)
  have hE_cont : Continuous E_ν := (hπS.mul (partialDeriv_continuous_of_contDiff hS ν₀)).sub
    ((continuous_finsetSum Finset.univ fun μ _ ↦ ((continuous_apply μ).comp hJ.continuous).mul
      (((partialDeriv_continuous_of_contDiff (contDiff_comp_proj hπ ν₀) μ).sub
        (partialDeriv_continuous_of_contDiff (contDiff_comp_proj hπ μ) ν₀)).congr fun x ↦
          (curl4_apply π x μ ν₀).symm)).add
      (((continuous_apply ν₀).comp hπ.continuous).mul (continuous_div4 hJ)))
  suffices E_ν x₀ = 0 by linarith
  refine eq_zero_of_integral_bump_mul_eq_zero hE_cont (fun φ hφ hcs ↦ ?_) x₀
  let ε : (Fin 4 → ℝ) → Fin 4 → ℝ := fun y ↦ φ y • Pi.single ν₀ (1 : ℝ)
  have hε_c1 : ContDiff ℝ 1 ε := (hφ.smul contDiff_const).of_le (by simp)
  have hpt x : variationIntegrand J π S πS ε x =
      φ x * E_ν x + div4 (fun y ν ↦ pair4 (π y) (ε y) * J y ν) x := by
    rw [variationIntegrand_eq_eulerLagrange_add_div4 (S := S) (πS := πS)
      (diffAt_vec hJ x) (diffAt_vec hπ x) (diffAt_vec hε_c1 x)]
    simp only [ε, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; rfl
  obtain ⟨hi2, hz2⟩ := div4_variation_zero hπ hε_c1 hJ hcs.smul_right
  have htot := hinv ε (hφ.smul contDiff_const) hcs.smul_right; simp_rw [hpt] at htot
  rwa [integral_add ((hφ.continuous.fun_mul hE_cont).integrable_of_hasCompactSupport
    hcs.mul_right) hi2, hz2, add_zero] at htot

/-- `C^1`-test-function variant of `carter_equation_of_diffeo_invariance` (`\la{1111}`). -/
theorem carter_equation_of_diffeo_invariance_c1
    {J π : (Fin 4 → ℝ) → Fin 4 → ℝ} {S πS : (Fin 4 → ℝ) → ℝ}
    (hJ : ContDiff ℝ 1 J) (hπ : ContDiff ℝ 1 π) (hS : ContDiff ℝ 1 S) (hπS : Continuous πS)
    (hinv : ∀ ε : (Fin 4 → ℝ) → Fin 4 → ℝ, ContDiff ℝ 1 ε → HasCompactSupport ε →
      ∫ x, variationIntegrand J π S πS ε x = 0) :
    ∀ (x : Fin 4 → ℝ) (ν : Fin 4),
      ∑ μ : Fin 4, J x μ * curl4 π x μ ν + π x ν * div4 J x =
        πS x * Dynamics.partialDeriv ν S x :=
  carter_equation_of_diffeo_invariance hJ hπ hS hπS fun ε hε hs ↦ hinv ε (hε.of_le (by simp)) hs

private lemma integral_neg_pair4_grad_eq_integral_mul_div4 {I : (Fin 4 → ℝ) → Fin 4 → ℝ}
    (hI : ContDiff ℝ 1 I) {φ : (Fin 4 → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hcs : HasCompactSupport φ) :
    ∫ x, (-pair4 (I x) (Dynamics.grad φ x)) = ∫ x, φ x * div4 I x := by
  let w : (Fin 4 → ℝ) → Fin 4 → ℝ := fun y μ ↦ φ y * I y μ
  have hw_cd : ContDiff ℝ 1 w :=
    contDiff_pi.mpr fun μ ↦ (hφ.of_le (by simp)).mul (contDiff_comp_proj hI μ)
  have hw_supp : HasCompactSupport w := hcs.mono fun y hy hφy ↦ hy <| funext fun μ ↦ by
    simp only [w, hφy, zero_mul, Pi.zero_apply]
  have hpt x : -pair4 (I x) (Dynamics.grad φ x) = φ x * div4 I x - div4 w x := by
    rw [div4_apply, pair4_def, div4_apply, Finset.mul_sum, ← Finset.sum_neg_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun μ _ ↦ by rw [Dynamics.partialDeriv_mul μ
      (hφ.differentiable (by norm_num) x) (diffAt_vec hI x μ), Dynamics.grad_apply]; ring
  simp_rw [hpt]; rw [integral_sub
      ((hφ.continuous.fun_mul (continuous_div4 hI)).integrable_of_hasCompactSupport hcs.mul_right)
      ((continuous_div4 hw_cd).integrable_of_hasCompactSupport (hasCompactSupport_div4 hw_supp)),
    integral_div4_eq_zero_of_hasCompactSupport hw_cd hw_supp, sub_zero]

/-- **Noether conservation law** (`\la{1111}`, `\eq{224}`): vanishing gauge variation
`-∫ I^μ ∂_μ δΘ = 0` for all smooth compactly supported `δΘ` yields `∂_μ I^μ = 0`. -/
theorem noether_conservation_of_gauge_invariance
    {I : (Fin 4 → ℝ) → Fin 4 → ℝ} (hI : ContDiff ℝ 1 I)
    (hinv : ∀ δΘ : (Fin 4 → ℝ) → ℝ, ContDiff ℝ ∞ δΘ → HasCompactSupport δΘ →
      ∫ x, (-pair4 (I x) (Dynamics.grad δΘ x)) = 0) :
    ∀ x : Fin 4 → ℝ, div4 I x = 0 := by
  refine eq_zero_of_integral_bump_mul_eq_zero (continuous_div4 hI) fun φ hφ hcs ↦ ?_
  rw [← integral_neg_pair4_grad_eq_integral_mul_div4 hI hφ hcs, hinv φ hφ hcs]

/-- `C^1`-test-function variant of `noether_conservation_of_gauge_invariance` (`\eq{224}`). -/
theorem noether_conservation_of_gauge_invariance_c1
    {I : (Fin 4 → ℝ) → Fin 4 → ℝ} (hI : ContDiff ℝ 1 I)
    (hinv : ∀ δΘ : (Fin 4 → ℝ) → ℝ, ContDiff ℝ 1 δΘ → HasCompactSupport δΘ →
      ∫ x, (-pair4 (I x) (Dynamics.grad δΘ x)) = 0) :
    ∀ x : Fin 4 → ℝ, div4 I x = 0 :=
  noether_conservation_of_gauge_invariance hI fun δΘ hδ hs ↦ hinv δΘ (hδ.of_le (by simp)) hs

end CarterVariational

/-! ### Perfect fluid Hamiltonian `\la{Pressure}` (`main.tex:558-577`) -/

section PerfectFluidHamiltonian

/-- Action density `-P` of the perfect-fluid Hamilton functional `Λ₀ = -∫ P` (`\la{Pressure}`). -/
def perfectFluidActionDensity (P : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) : ℝ := -P x
theorem perfectFluidActionDensity_def (P : (Fin 4 → ℝ) → ℝ) :
    perfectFluidActionDensity P = fun x ↦ -P x := by rfl
@[simp] theorem perfectFluidActionDensity_apply (P : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) :
    perfectFluidActionDensity P x = -P x := by rfl

/-- Legendre identity `-P = p_μ n^μ + ε` (`main.tex:566`) via `perfectFluidActionDensity`. -/
theorem perfectFluidActionDensity_eq_pair4_add_energy (eps : ℝ → ℝ → ℝ) (S : (Fin 4 → ℝ) → ℝ)
    {nVec : (Fin 4 → ℝ) → Fin 4 → ℝ} {x : Fin 4 → ℝ} (hn : IsTimelikeCurrent (nVec x)) :
    perfectFluidActionDensity (fun y ↦ isoPressure eps (particleDensity (nVec y)) (S y)) x =
      pair4 (isoMomentum eps (S x) (nVec x)) (nVec x) + eps (particleDensity (nVec x)) (S x) := by
  rw [perfectFluidActionDensity_apply]; exact neg_pressure_eq_pair4_add_energy eps (S x) hn

/-- **Perfect-fluid variation identity** (`\la{21}` → `\la{28}`): variation of `-P`
along `(nFam t, SFam t, ΘFam t)` at `t₀` equals `n^μ δπ_μ + (∂_S ε) δS - n^μ ∂_μ δΘ`. -/
theorem perfectFluid_pressure_variation {eps : ℝ → ℝ → ℝ}
    {nFam : ℝ → (Fin 4 → ℝ) → Fin 4 → ℝ} {SFam ΘFam : ℝ → (Fin 4 → ℝ) → ℝ}
    {A : (Fin 4 → ℝ) → Fin 4 → ℝ} {t₀ : ℝ} {x : Fin 4 → ℝ}
    (heps : ContDiffAt ℝ 2 (Function.uncurry eps) (particleDensity (nFam t₀ x), SFam t₀ x))
    (hn : DifferentiableAt ℝ (fun t ↦ nFam t x) t₀)
    (hS : DifferentiableAt ℝ (fun t ↦ SFam t x) t₀)
    (hΘ : ContDiffAt ℝ 2 (Function.uncurry ΘFam) (t₀, x))
    (htime : IsTimelikeCurrent (nFam t₀ x)) :
    let πFam := fun t y μ ↦
      isoMomentum eps (SFam t y) (nFam t y) μ + A y μ + Dynamics.partialDeriv μ (ΘFam t) y
    let δΘ := fun y ↦ deriv (fun t ↦ ΘFam t y) t₀
    deriv (fun t ↦ perfectFluidActionDensity
        (fun y ↦ isoPressure eps (particleDensity (nFam t y)) (SFam t y)) x) t₀ =
      pair4 (nFam t₀ x) (fun μ ↦ deriv (fun t ↦ πFam t x μ) t₀) +
        isoTemperature eps (particleDensity (nFam t₀ x)) (SFam t₀ x) *
          deriv (fun t ↦ SFam t x) t₀ - pair4 (nFam t₀ x) (Dynamics.grad δΘ x) := by
  intro πFam δΘ
  let nAux : (Fin 4 → ℝ) → Fin 4 → ℝ := fun z ↦ nFam (z 0) x
  let SAux : (Fin 4 → ℝ) → ℝ := fun z ↦ SFam (z 0) x; let z₀ : Fin 4 → ℝ := fun _ ↦ t₀
  have hproj0 := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 4) z₀
  have hnAux : DifferentiableAt ℝ nAux z₀ := show DifferentiableAt ℝ
    ((fun t ↦ nFam t x) ∘ fun z : Fin 4 → ℝ ↦ z 0) z₀ from hn.comp z₀ hproj0.differentiableAt
  have hSAux : DifferentiableAt ℝ SAux z₀ := show DifferentiableAt ℝ
    ((fun t ↦ SFam t x) ∘ fun z : Fin 4 → ℝ ↦ z 0) z₀ from hS.comp z₀ hproj0.differentiableAt
  have hline : DifferentiableAt ℝ (fun t : ℝ ↦ fun _ : Fin 4 ↦ t) t₀ :=
    differentiableAt_pi.mpr fun _ ↦ differentiableAt_id
  have h21 :=
    hasFDerivAt_pressure_neg (nVec := nAux) (S := SAux) (x := z₀) heps hnAux hSAux htime 0
  have hpd_eq (f : ℝ → ℝ) :
      Dynamics.partialDeriv 0 (fun z : Fin 4 → ℝ ↦ f (z 0)) z₀ = deriv f t₀ := by
    change fderiv ℝ (f ∘ fun z : Fin 4 → ℝ ↦ z 0) z₀ (Pi.single 0 1) = deriv f t₀
    by_cases hf : DifferentiableAt ℝ f t₀
    · rw [(hf.hasDerivAt.hasFDerivAt.comp z₀ hproj0).fderiv]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
        Pi.single_eq_same, ContinuousLinearMap.toSpanSingleton_apply, one_smul]
    · rw [fderiv_zero_of_not_differentiableAt fun hd ↦ hf <| show DifferentiableAt ℝ
            ((f ∘ fun z : Fin 4 → ℝ ↦ z 0) ∘ fun t : ℝ ↦ fun _ ↦ t) t₀ from hd.comp t₀ hline,
          deriv_zero_of_not_differentiableAt hf]; rfl
  dsimp only [nAux, SAux] at h21
  rw [hpd_eq (fun t ↦ isoPressure eps (particleDensity (nFam t x)) (SFam t x)),
    hpd_eq (fun t ↦ SFam t x), ← isoTemperature_apply] at h21
  simp_rw [fun μ ↦ hpd_eq (fun t ↦ isoMomentum eps (SFam t x) (nFam t x) μ)] at h21
  have hp_diff (μ : Fin 4) :
      DifferentiableAt ℝ (fun t ↦ isoMomentum eps (SFam t x) (nFam t x) μ) t₀ :=
    show DifferentiableAt ℝ
        ((fun z ↦ isoMomentum eps (SAux z) (nAux z) μ) ∘ fun t : ℝ ↦ fun _ ↦ t) t₀ from
      (differentiableAt_isoMomentum (nVec := nAux) (S := SAux) (x := z₀)
        heps hnAux hSAux htime μ).comp t₀ hline
  let F := Function.uncurry ΘFam
  have hF_ev := (hΘ.eventually (by norm_num)).mono fun _ h ↦ h.differentiableAt (by norm_num)
  have hF' := (hΘ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have ht_line (y : Fin 4 → ℝ) (t : ℝ) := (hasDerivAt_id' t).prodMk (hasDerivAt_const t y)
  have hy_slice t y : HasFDerivAt (fun z : Fin 4 → ℝ ↦ (t, z))
      (ContinuousLinearMap.inr ℝ ℝ (Fin 4 → ℝ)) y :=
    ((hasFDerivAt_const t y).prodMk (hasFDerivAt_id y)).congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ rfl)
  have hd_t (μ : Fin 4) : HasDerivAt (fun t ↦ Dynamics.partialDeriv μ (ΘFam t) x)
      (fderiv ℝ (fderiv ℝ F) (t₀, x) ((1 : ℝ), (0 : Fin 4 → ℝ)) (0, Pi.single μ 1)) t₀ := by
    have h0 := (hF'.hasFDerivAt.comp_hasDerivAt t₀ (ht_line x t₀)).clm_apply
      (hasDerivAt_const t₀ ((0 : ℝ), Pi.single μ (1 : ℝ)))
    rw [map_zero, add_zero] at h0
    exact h0.congr_of_eventuallyEq (((ht_line x t₀).continuousAt.eventually hF_ev).mono
      fun t ht ↦ show Dynamics.partialDeriv μ (F ∘ fun z : Fin 4 → ℝ ↦ (t, z)) x = _ by
        rw [Dynamics.partialDeriv_apply, (ht.hasFDerivAt.comp x (hy_slice t x)).fderiv]; rfl)
  have hδ_fd : HasFDerivAt δΘ (((fderiv ℝ (fderiv ℝ F) (t₀, x)).comp
      (ContinuousLinearMap.inr ℝ ℝ (Fin 4 → ℝ))).flip ((1 : ℝ), (0 : Fin 4 → ℝ))) x :=
    (((hF'.hasFDerivAt.comp x (hy_slice t₀ x)).clm_apply
      (hasFDerivAt_const ((1 : ℝ), (0 : Fin 4 → ℝ)) x)).congr_of_eventuallyEq
      (((hy_slice t₀ x).continuousAt.eventually hF_ev).mono fun y hy ↦ by
        change deriv (F ∘ fun s : ℝ ↦ (s, y)) t₀ = _
        rw [(hy.hasFDerivAt.comp_hasDerivAt t₀ (ht_line y t₀)).deriv]; rfl)).congr_fderiv
      (by simp only [ContinuousLinearMap.comp_zero, zero_add]; rfl)
  have hπ_d (μ : Fin 4) : deriv (fun t ↦ πFam t x μ) t₀ =
      deriv (fun t ↦ isoMomentum eps (SFam t x) (nFam t x) μ) t₀ +
        Dynamics.partialDeriv μ δΘ x := by
    rw [show (fun t ↦ πFam t x μ) = fun t ↦ (isoMomentum eps (SFam t x) (nFam t x) μ + A x μ) +
        Dynamics.partialDeriv μ (ΘFam t) x from rfl,
      deriv_fun_add ((hp_diff μ).add_const (A x μ)) (hd_t μ).differentiableAt,
      deriv_add_const, (hd_t μ).deriv, Dynamics.partialDeriv_apply, hδ_fd.fderiv,
      (hΘ.isSymmSndFDerivAt (by simp)).eq ((1 : ℝ), (0 : Fin 4 → ℝ)) (0, Pi.single μ 1)]; rfl
  simp_rw [perfectFluidActionDensity_apply, pair4_def]; rw [deriv.fun_neg]
  simp_rw [hπ_d, Dynamics.grad_apply, mul_add, Finset.sum_add_distrib]; linarith [h21]

private lemma contDiff_particleDensity_of_timelike {nVec : (Fin 4 → ℝ) → Fin 4 → ℝ}
    (hn : ContDiff ℝ 1 nVec) (htime : ∀ x, IsTimelikeCurrent (nVec x)) :
    ContDiff ℝ 1 (fun y ↦ particleDensity (nVec y)) := by
  simp_rw [particleDensity_apply, minkowskiDot_def]
  exact contDiff_iff_contDiffAt.mpr fun x ↦ ((ContDiff.sum fun μ _ ↦ contDiff_const.mul
    ((contDiff_comp_proj hn μ).mul (contDiff_comp_proj hn μ))).neg.contDiffAt).sqrt
    (by simpa only [minkowskiDot_def] using ((isTimelikeCurrent_iff _).mp (htime x)).ne')
private lemma contDiff_isoThermo_uncurry {eps : ℝ → ℝ → ℝ}
    (heps : ContDiff ℝ 2 (Function.uncurry eps)) :
    ContDiff ℝ 1 (Function.uncurry (isoEnthalpy eps)) ∧
      ContDiff ℝ 1 (Function.uncurry (isoTemperature eps)) :=
  have he (q : ℝ × ℝ) := (heps.differentiable (by norm_num) q).hasFDerivAt
  have hp (d : ℝ × ℝ) {g : ℝ × ℝ → ℝ}
      (hg : ∀ q, g q = fderiv ℝ (Function.uncurry eps) q d) : ContDiff ℝ 1 g :=
    (funext hg).symm ▸ (heps.fderiv_right (by norm_num)).clm_apply contDiff_const
  ⟨hp (1, 0) fun q ↦ by rw [Function.uncurry_apply_pair, isoEnthalpy_apply]; exact
    ((he q).comp_hasDerivAt q.1 ((hasDerivAt_id' q.1).prodMk (hasDerivAt_const q.1 q.2))).deriv,
    hp (0, 1) fun q ↦ by rw [Function.uncurry_apply_pair, isoTemperature_apply]; exact
    ((he q).comp_hasDerivAt q.2 ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id' q.2))).deriv⟩
private lemma contDiff_isoMomentum {eps : ℝ → ℝ → ℝ} {nVec : (Fin 4 → ℝ) → Fin 4 → ℝ}
    {S : (Fin 4 → ℝ) → ℝ} (heps : ContDiff ℝ 2 (Function.uncurry eps)) (hn : ContDiff ℝ 1 nVec)
    (hS : ContDiff ℝ 1 S) (htime : ∀ x, IsTimelikeCurrent (nVec x)) :
    ContDiff ℝ 1 (fun y ↦ isoMomentum eps (S y) (nVec y)) :=
  have hr := contDiff_particleDensity_of_timelike hn htime
  contDiff_pi.mpr fun μ ↦ by
    simp_rw [isoMomentum_apply, lowerIndex_apply, fourVelocity_apply, div_eq_mul_inv]
    exact ((contDiff_isoThermo_uncurry heps).1.comp (hr.prodMk hS)).mul (contDiff_const.mul
      ((contDiff_comp_proj hn μ).mul (hr.inv fun x ↦ particleDensity_ne_zero (htime x))))
private lemma contDiff_canonicalMomentum {eps : ℝ → ℝ → ℝ}
    {nVec A : (Fin 4 → ℝ) → Fin 4 → ℝ} {S Θ : (Fin 4 → ℝ) → ℝ}
    (heps : ContDiff ℝ 2 (Function.uncurry eps)) (hn : ContDiff ℝ 1 nVec) (hS : ContDiff ℝ 1 S)
    (hA : ContDiff ℝ 1 A) (hΘ : ContDiff ℝ 2 Θ) (htime : ∀ x, IsTimelikeCurrent (nVec x)) :
    ContDiff ℝ 1 (fun y μ ↦
      isoMomentum eps (S y) (nVec y) μ + A y μ + Dynamics.partialDeriv μ Θ y) :=
  contDiff_pi.mpr fun μ ↦ ((contDiff_comp_proj (contDiff_isoMomentum heps hn hS htime) μ).add
    (contDiff_comp_proj hA μ)).add ((hΘ.fderiv_right (by norm_num)).clm_apply contDiff_const)
private lemma curl4_canonical_eq_vorticity {p A : (Fin 4 → ℝ) → Fin 4 → ℝ} {Θ : (Fin 4 → ℝ) → ℝ}
    {x : Fin 4 → ℝ} (hp : DifferentiableAt ℝ p x) (hA : DifferentiableAt ℝ A x)
    (hΘ : ContDiffAt ℝ 2 Θ x) (μ ν : Fin 4) :
    curl4 (fun y α ↦ p y α + A y α + Dynamics.partialDeriv α Θ y) x μ ν =
      vorticityTensor p (curl4 A) x μ ν := by
  rw [curl4_add_grad (p := fun y α ↦ p y α + A y α) (fun _ _ ↦ rfl)
      (fun α ↦ (differentiableAt_pi.mp hp α).add (differentiableAt_pi.mp hA α)) hΘ μ ν,
    vorticityTensor_apply, curl4_apply, curl4_apply, curl4_apply,
    Dynamics.partialDeriv_add μ (differentiableAt_pi.mp hp ν) (differentiableAt_pi.mp hA ν),
    Dynamics.partialDeriv_add ν (differentiableAt_pi.mp hp μ) (differentiableAt_pi.mp hA μ)]
  ring
private lemma euler_canonical_iff_stress_divergence {eps : ℝ → ℝ → ℝ}
    {nVec A : (Fin 4 → ℝ) → Fin 4 → ℝ} {S Θ : (Fin 4 → ℝ) → ℝ}
    (heps : ContDiff ℝ 2 (Function.uncurry eps)) (hn : ContDiff ℝ 1 nVec)
    (hS : ContDiff ℝ 1 S) (hA : ContDiff ℝ 1 A) (hΘ : ContDiff ℝ 2 Θ)
    (htime : ∀ x, IsTimelikeCurrent (nVec x)) {x : Fin 4 → ℝ} (hdiv : div4 nVec x = 0)
    (ν : Fin 4) :
    (∑ μ : Fin 4, nVec x μ * curl4 (fun y α ↦
        isoMomentum eps (S y) (nVec y) α + A y α + Dynamics.partialDeriv α Θ y) x μ ν =
      isoTemperature eps (particleDensity (nVec x)) (S x) * Dynamics.partialDeriv ν S x) ↔
    tensorDiv4 (stressTensor nVec (fun y ↦ isoMomentum eps (S y) (nVec y))
      (fun y ↦ isoPressure eps (particleDensity (nVec y)) (S y))) x ν =
      ∑ lam : Fin 4, curl4 A x ν lam * nVec x lam := by
  have heq := thermo_euler_equiv_stress_divergence (ν := ν) (F := curl4 A) heps.contDiffAt
    (hn.differentiable (by norm_num) x) (hS.differentiable (by norm_num) x) (htime x)
    (fun μ lam ↦ curl4_antisymm A x lam μ)
  simp_rw [← curl4_canonical_eq_vorticity (Θ := Θ)
    ((contDiff_isoMomentum heps hn hS htime).differentiable (by norm_num) x)
    (hA.differentiable (by norm_num) x) hΘ.contDiffAt] at heq
  rwa [hdiv, mul_zero, add_zero] at heq

/-- **Perfect-fluid Euler / Lichnerowicz equations from Hamilton's principle** (`\la{341}`,
`\la{Pressure}`, `\la{31}`, `\la{153}`, `\la{T1}`): invariance of `Λ₀ = -∫ P` yields
`div4 nVec = 0`, `n^μ curl(π)_{μν} = (∂_S ε) ∂_ν S`, and `∂_μ T^μ_ν = F_{νλ} n^λ`. -/
theorem perfectFluid_euler_of_hamilton_invariance {eps : ℝ → ℝ → ℝ}
    {nVec A : (Fin 4 → ℝ) → Fin 4 → ℝ} {S Θ : (Fin 4 → ℝ) → ℝ}
    (heps : ContDiff ℝ 2 (Function.uncurry eps)) (hn : ContDiff ℝ 1 nVec) (hS : ContDiff ℝ 1 S)
    (hA : ContDiff ℝ 1 A) (hΘ : ContDiff ℝ 2 Θ) (htime : ∀ x, IsTimelikeCurrent (nVec x))
    (hdiffeo : ∀ ε : (Fin 4 → ℝ) → Fin 4 → ℝ, ContDiff ℝ ∞ ε → HasCompactSupport ε →
      ∫ x, variationIntegrand nVec
        (fun y μ ↦ isoMomentum eps (S y) (nVec y) μ + A y μ + Dynamics.partialDeriv μ Θ y) S
        (fun y ↦ isoTemperature eps (particleDensity (nVec y)) (S y)) ε x = 0)
    (hgauge : ∀ δΘ : (Fin 4 → ℝ) → ℝ, ContDiff ℝ ∞ δΘ → HasCompactSupport δΘ →
      ∫ x, (-pair4 (nVec x) (Dynamics.grad δΘ x)) = 0) :
    let p := fun y ↦ isoMomentum eps (S y) (nVec y)
    let π := fun y μ ↦ p y μ + A y μ + Dynamics.partialDeriv μ Θ y
    let πS := fun y ↦ isoTemperature eps (particleDensity (nVec y)) (S y)
    let P := fun y ↦ isoPressure eps (particleDensity (nVec y)) (S y)
    (∀ x, div4 nVec x = 0) ∧
    (∀ x ν, ∑ μ : Fin 4, nVec x μ * curl4 π x μ ν = πS x * Dynamics.partialDeriv ν S x) ∧
    (∀ x ν, tensorDiv4 (stressTensor nVec p P) x ν =
      ∑ lam : Fin 4, curl4 A x ν lam * nVec x lam) := by
  intro p π πS P
  have hπS : Continuous πS := (contDiff_isoThermo_uncurry heps).2.continuous.comp
    ((contDiff_particleDensity_of_timelike hn htime).continuous.prodMk hS.continuous)
  have hdiv := noether_conservation_of_gauge_invariance hn hgauge
  have heuler x ν : ∑ μ : Fin 4, nVec x μ * curl4 π x μ ν =
      πS x * Dynamics.partialDeriv ν S x := by
    simpa only [hdiv x, mul_zero, add_zero] using carter_equation_of_diffeo_invariance hn
      (contDiff_canonicalMomentum heps hn hS hA hΘ htime) hS hπS hdiffeo x ν
  exact ⟨hdiv, heuler, fun x ν ↦
    (euler_canonical_iff_stress_divergence heps hn hS hA hΘ htime (hdiv x) ν).mp (heuler x ν)⟩

/-- Neutral specialization (`A = 0`) of `perfectFluid_euler_of_hamilton_invariance`, yielding
`∂_μ T^μ_ν = 0` (`\la{T}`). -/
theorem perfectFluid_euler_of_hamilton_invariance_zeroA {eps : ℝ → ℝ → ℝ}
    {nVec : (Fin 4 → ℝ) → Fin 4 → ℝ} {S Θ : (Fin 4 → ℝ) → ℝ}
    (heps : ContDiff ℝ 2 (Function.uncurry eps)) (hn : ContDiff ℝ 1 nVec) (hS : ContDiff ℝ 1 S)
    (hΘ : ContDiff ℝ 2 Θ) (htime : ∀ x, IsTimelikeCurrent (nVec x))
    (hdiffeo : ∀ ε : (Fin 4 → ℝ) → Fin 4 → ℝ, ContDiff ℝ ∞ ε → HasCompactSupport ε →
      ∫ x, variationIntegrand nVec
        (fun y μ ↦ isoMomentum eps (S y) (nVec y) μ + Dynamics.partialDeriv μ Θ y) S
        (fun y ↦ isoTemperature eps (particleDensity (nVec y)) (S y)) ε x = 0)
    (hgauge : ∀ δΘ : (Fin 4 → ℝ) → ℝ, ContDiff ℝ ∞ δΘ → HasCompactSupport δΘ →
      ∫ x, (-pair4 (nVec x) (Dynamics.grad δΘ x)) = 0) :
    let p := fun y ↦ isoMomentum eps (S y) (nVec y)
    let π := fun y μ ↦ p y μ + Dynamics.partialDeriv μ Θ y
    let πS := fun y ↦ isoTemperature eps (particleDensity (nVec y)) (S y)
    let P := fun y ↦ isoPressure eps (particleDensity (nVec y)) (S y)
    (∀ x, div4 nVec x = 0) ∧
    (∀ x ν, ∑ μ : Fin 4, nVec x μ * curl4 π x μ ν = πS x * Dynamics.partialDeriv ν S x) ∧
    (∀ x ν, tensorDiv4 (stressTensor nVec p P) x ν = 0) := by
  have hres := perfectFluid_euler_of_hamilton_invariance (A := 0) heps hn hS contDiff_const hΘ
    htime (by simpa only [Pi.zero_apply, add_zero] using hdiffeo) hgauge
  exact ⟨hres.1, by simpa only [Pi.zero_apply, add_zero] using hres.2.1, fun x ν ↦ by
    simpa only [curl4_apply, Pi.zero_apply, Dynamics.partialDeriv_const, sub_self, zero_mul,
      Finset.sum_const_zero] using hres.2.2 x ν⟩

/-- Converse to `perfectFluid_euler_of_hamilton_invariance`: `div4 nVec = 0` and
`∂_μ T^μ_ν = F_{νλ} n^λ` imply vanishing diffeomorphism and gauge variations of `Λ₀`. -/
theorem perfectFluid_hamilton_invariance_of_euler {eps : ℝ → ℝ → ℝ}
    {nVec A : (Fin 4 → ℝ) → Fin 4 → ℝ} {S Θ : (Fin 4 → ℝ) → ℝ}
    (heps : ContDiff ℝ 2 (Function.uncurry eps)) (hn : ContDiff ℝ 1 nVec) (hS : ContDiff ℝ 1 S)
    (hA : ContDiff ℝ 1 A) (hΘ : ContDiff ℝ 2 Θ) (htime : ∀ x, IsTimelikeCurrent (nVec x))
    (hdiv : ∀ x, div4 nVec x = 0)
    (htensor : ∀ x ν,
      tensorDiv4 (stressTensor nVec (fun y ↦ isoMomentum eps (S y) (nVec y))
        (fun y ↦ isoPressure eps (particleDensity (nVec y)) (S y))) x ν =
        ∑ lam : Fin 4, curl4 A x ν lam * nVec x lam) :
    let p := fun y ↦ isoMomentum eps (S y) (nVec y)
    let π := fun y μ ↦ p y μ + A y μ + Dynamics.partialDeriv μ Θ y
    let πS := fun y ↦ isoTemperature eps (particleDensity (nVec y)) (S y)
    (∀ ε : (Fin 4 → ℝ) → Fin 4 → ℝ, ContDiff ℝ ∞ ε → HasCompactSupport ε →
      ∫ x, variationIntegrand nVec π S πS ε x = 0) ∧
    (∀ δΘ : (Fin 4 → ℝ) → ℝ, ContDiff ℝ ∞ δΘ → HasCompactSupport δΘ →
      ∫ x, (-pair4 (nVec x) (Dynamics.grad δΘ x)) = 0) := by
  intro p π πS; have hπ_cd := contDiff_canonicalMomentum heps hn hS hA hΘ htime
  refine ⟨fun ε hε hs ↦ ?_, fun δΘ hδ hs ↦ ?_⟩
  · have hε_c1 : ContDiff ℝ 1 ε := hε.of_le (by simp)
    rw [show variationIntegrand nVec π S πS ε = div4 (fun y ν ↦ pair4 (π y) (ε y) * nVec y ν)
        from funext fun x ↦ by
      rw [variationIntegrand_eq_eulerLagrange_add_div4 (S := S) (πS := πS) (diffAt_vec hn x)
          (diffAt_vec hπ_cd x) (diffAt_vec hε_c1 x), Finset.sum_eq_zero fun ν _ ↦ by
        rw [(euler_canonical_iff_stress_divergence heps hn hS hA hΘ htime (hdiv x) ν).mpr
          (htensor x ν), hdiv x, mul_zero, add_zero, sub_self, mul_zero], zero_add]]
    exact (div4_variation_zero hπ_cd hε_c1 hn hs).2
  · rw [integral_neg_pair4_grad_eq_integral_mul_div4 hn hδ hs]
    simp_rw [hdiv, mul_zero, integral_zero]

/-- Non-vacuity witness for the perfect-fluid Hamilton principle: smooth timelike rotational
baroclinic fluid (`ε = n²+S`, `n = (2,0,0,0)`, `S = 2x¹`, `A = (0,x⁰,0,0)`, `Θ = (x²)² + x²`)
with `div4 n = 0`, `curl4 π 0 0 1 ≠ 0`, `∂₁ S 0 ≠ 0`, `∂₂ Θ 0 ≠ 0`, `\la{31}`, & invariances. -/
theorem perfectFluid_hamilton_nonvacuous :
    ∃ (eps : ℝ → ℝ → ℝ) (nVec A : (Fin 4 → ℝ) → Fin 4 → ℝ) (S Θ : (Fin 4 → ℝ) → ℝ),
      ContDiff ℝ 2 (Function.uncurry eps) ∧ ContDiff ℝ 1 nVec ∧ ContDiff ℝ 1 S ∧
      ContDiff ℝ 1 A ∧ ContDiff ℝ 2 Θ ∧ (∀ x, IsTimelikeCurrent (nVec x)) ∧
      (∀ x, div4 nVec x = 0) ∧
      curl4 (fun y μ ↦ isoMomentum eps (S y) (nVec y) μ + A y μ +
        Dynamics.partialDeriv μ Θ y) 0 0 1 ≠ 0 ∧
      Dynamics.partialDeriv 1 S 0 ≠ 0 ∧ Dynamics.partialDeriv 2 Θ 0 ≠ 0 ∧
      (∀ x ν, ∑ μ : Fin 4, nVec x μ * curl4 (fun y α ↦
          isoMomentum eps (S y) (nVec y) α + A y α + Dynamics.partialDeriv α Θ y) x μ ν =
        isoTemperature eps (particleDensity (nVec x)) (S x) *
          Dynamics.partialDeriv ν S x) ∧
      (∀ ε : (Fin 4 → ℝ) → Fin 4 → ℝ, ContDiff ℝ ∞ ε → HasCompactSupport ε →
        ∫ x, variationIntegrand nVec (fun y μ ↦ isoMomentum eps (S y) (nVec y) μ +
          A y μ + Dynamics.partialDeriv μ Θ y) S
          (fun y ↦ isoTemperature eps (particleDensity (nVec y)) (S y)) ε x = 0) ∧
      (∀ δΘ : (Fin 4 → ℝ) → ℝ, ContDiff ℝ ∞ δΘ → HasCompactSupport δΘ →
        ∫ x, (-pair4 (nVec x) (Dynamics.grad δΘ x)) = 0) := by
  let eps : ℝ → ℝ → ℝ := fun r s ↦ r ^ 2 + s
  let nVec : (Fin 4 → ℝ) → Fin 4 → ℝ := fun _ μ ↦ if μ = 0 then 2 else 0
  let A : (Fin 4 → ℝ) → Fin 4 → ℝ := fun y μ ↦ if μ = 1 then y 0 else 0
  let S : (Fin 4 → ℝ) → ℝ := fun y ↦ 2 * y 1; let Θ : (Fin 4 → ℝ) → ℝ := fun y ↦ y 2 ^ 2 + y 2
  let π := fun y μ ↦ isoMomentum eps (S y) (nVec y) μ + A y μ + Dynamics.partialDeriv μ Θ y
  have heps : ContDiff ℝ 2 (Function.uncurry eps) :=
    (contDiff_fst.pow 2).add contDiff_snd (E := ℝ × ℝ)
  have hS : ContDiff ℝ 1 S := contDiff_const.mul (contDiff_comp_proj contDiff_id 1)
  have hA : ContDiff ℝ 1 A := contDiff_pi.mpr fun μ ↦ by
    by_cases h : μ = 1 <;> simp only [A, h, ↓reduceIte]
    exacts [contDiff_comp_proj contDiff_id 0, contDiff_const]
  have hΘ : ContDiff ℝ 2 Θ :=
    ((contDiff_comp_proj contDiff_id 2).pow 2).add (contDiff_comp_proj contDiff_id 2)
  have htime x : IsTimelikeCurrent (nVec x) := by
    rw [isTimelikeCurrent_iff, minkowskiDot_apply]; norm_num [nVec]
  have hdiv x : div4 nVec x = 0 := by
    rw [div4_apply]; exact Finset.sum_eq_zero fun μ _ ↦ Dynamics.partialDeriv_const μ _ x
  have hp_const x : isoMomentum eps (S x) (nVec x) = fun μ ↦ if μ = 0 then -4 else 0 := by
    have hd : particleDensity (nVec x) = 2 := by
      rw [particleDensity_apply, minkowskiDot_apply]; norm_num [nVec]
      exact (Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)).mpr (by norm_num)
    have hw : isoEnthalpy eps 2 (S x) = 4 := by
      rw [isoEnthalpy_apply, ((hasDerivAt_pow 2 (2 : ℝ)).add_const (S x)).deriv]; norm_num
    ext μ; rw [isoMomentum_apply, lowerIndex_apply, fourVelocity_apply, hd, hw, minkowskiSign_def]
    by_cases h : μ = 0 <;> simp only [h, ↓reduceIte, nVec] <;> norm_num
  have hT1 x : isoTemperature eps (particleDensity (nVec x)) (S x) = 1 := by
    rw [isoTemperature_apply]; exact ((hasDerivAt_id (S x)).const_add _).deriv
  have hcurlA x μ ν : curl4 A x μ ν =
      if μ = 0 ∧ ν = 1 then 1 else if μ = 1 ∧ ν = 0 then -1 else 0 := by
    have hpd i j :
        Dynamics.partialDeriv i (fun y ↦ A y j) x = if i = 0 ∧ j = 1 then 1 else 0 := by
      by_cases hj : j = 1
      · subst hj; by_cases hi : i = 0
        · subst hi; simp only [A, ↓reduceIte, and_self, Dynamics.partialDeriv_coord_self]
        · simp only [A, ↓reduceIte, hi, false_and, Dynamics.partialDeriv_coord_of_ne hi]
      · simp only [A, hj, ↓reduceIte, and_false, Dynamics.partialDeriv_const]
    rw [curl4_apply, hpd μ ν, hpd ν μ]; fin_cases μ <;> fin_cases ν <;> norm_num
  have hcurlπ x μ ν : curl4 π x μ ν = curl4 A x μ ν := by
    rw [curl4_canonical_eq_vorticity ((contDiff_isoMomentum heps contDiff_const hS
        htime).differentiable (by norm_num) x) (hA.differentiable (by norm_num) x) hΘ.contDiffAt,
      vorticityTensor_apply, show curl4 (fun y ↦ isoMomentum eps (S y) (nVec y)) x μ ν = 0 from by
        simp only [hp_const, curl4_apply, Dynamics.partialDeriv_const, sub_self], zero_add]
  have hS_pd x ν : Dynamics.partialDeriv ν S x = if ν = 1 then 2 else 0 := by
    by_cases hν : ν = 1
    · subst hν; simp only [S, ↓reduceIte, Dynamics.partialDeriv_const_mul,
        Dynamics.partialDeriv_coord_self, mul_one]
    · simp only [S, hν, ↓reduceIte, Dynamics.partialDeriv_const_mul,
        Dynamics.partialDeriv_coord_of_ne hν, mul_zero]
  have heuler x ν : ∑ μ : Fin 4, nVec x μ * curl4 π x μ ν =
      isoTemperature eps (particleDensity (nVec x)) (S x) * Dynamics.partialDeriv ν S x := by
    simp_rw [hcurlπ, hcurlA, hT1, hS_pd, Fin.sum_univ_four]; fin_cases ν <;> norm_num [nVec]
  have hinv := perfectFluid_hamilton_invariance_of_euler heps contDiff_const hS hA hΘ htime hdiv
    fun x ν ↦ (euler_canonical_iff_stress_divergence heps contDiff_const hS hA hΘ htime (hdiv x)
      ν).mp (heuler x ν)
  have hdΘ : Dynamics.partialDeriv 2 Θ 0 ≠ 0 := by
    rw [Dynamics.partialDeriv_apply, (((hasFDerivAt_apply (𝕜 := ℝ) (2 : Fin 4)
      (0 : Fin 4 → ℝ)).pow 2).fun_add (hasFDerivAt_apply 2 (0 : Fin 4 → ℝ))).fderiv]; norm_num
  exact ⟨eps, nVec, A, S, Θ, heps, contDiff_const, hS, hA, hΘ, htime, hdiv,
    by rw [hcurlπ 0 0 1, hcurlA 0 0 1]; norm_num, by rw [hS_pd 0 1]; norm_num, hdΘ, heuler,
    hinv.1, hinv.2⟩

end PerfectFluidHamiltonian

end Papers.arxiv_2403_19909
