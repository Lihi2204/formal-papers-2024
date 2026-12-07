module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Lopes Cardoso, Damián Mayorga Peña,
   Suresh Nampuri, "Classical integrability in the presence of a cosmological constant: analytic
   and machine learning results", arXiv:2404.18247 (v3), https://arxiv.org/abs/2404.18247, DOI:
   https://doi.org/10.1002/prop.202400267. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_18247.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# 2D Dimensional Reduction, Field Equations, and Appendix A Variations (`arXiv:2404.18247v3`)

Formalization of Section `\ref{sec:2dr}` and Appendix `\ref{sec:eomsL2}` of
Cardoso–Mayorga Peña–Nampuri (`arXiv:2404.18247v3`) under standard Lean axioms: 2D Hodge star,
Maurer–Cartan zero-curvature and variation identities, scalar contraction, curved-2D field
equations `(1639)-(1650)` and their Euler–Lagrange variations, reduction to flat-metric EOMs
`(1654)-(1669)`, and flat EOM solvability and consistency `(1677)-(1709)`.
-/

public section
namespace Papers.arxiv_2404_18247
open Matrix
open scoped Topology

private lemma scalar_mixed_deriv_comm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → ℝ → F} {x t : ℝ} (hf : ContDiffAt ℝ 2 (Function.uncurry f) (x, t)) :
    (∀ᶠ s in 𝓝 t, DifferentiableAt ℝ (fun y ↦ f y s) x) ∧
    (∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun s ↦ f y s) t) ∧
    DifferentiableAt ℝ (fun s ↦ deriv (fun y ↦ f y s) x) t ∧
    DifferentiableAt ℝ (fun y ↦ deriv (fun s ↦ f y s) t) x ∧
    deriv (fun s ↦ deriv (fun y ↦ f y s) x) t = deriv (fun y ↦ deriv (fun s ↦ f y s) t) x := by
  let u : ℝ × ℝ → F := Function.uncurry f
  have hu : ∀ᶠ p in 𝓝 (x, t), DifferentiableAt ℝ u p :=
    (hf.eventually (by simp)).mono fun p hp ↦ hp.differentiableAt (by simp)
  have hdfx : ∀ᶠ p : ℝ × ℝ in 𝓝 (x, t),
      HasDerivAt (fun y ↦ f y p.2) (fderiv ℝ u p (1, 0)) p.1 := hu.mono fun p hp ↦ by
    have h := hp.hasFDerivAt.comp_hasDerivAt p.1
      ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2))
    exact h
  have hdft : ∀ᶠ p : ℝ × ℝ in 𝓝 (x, t),
      HasDerivAt (fun s ↦ f p.1 s) (fderiv ℝ u p (0, 1)) p.2 := hu.mono fun p hp ↦ by
    have h := hp.hasFDerivAt.comp_hasDerivAt p.2
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2))
    exact h
  have ht : Filter.Tendsto (fun s : ℝ ↦ (x, s)) (𝓝 t) (𝓝 (x, t)) :=
    (continuousAt_const.prodMk continuousAt_id).tendsto
  have hx : Filter.Tendsto (fun y : ℝ ↦ (y, t)) (𝓝 x) (𝓝 (x, t)) :=
    (continuousAt_id.prodMk continuousAt_const).tendsto
  have hdf := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hd1 : HasDerivAt (fun s ↦ deriv (fun y ↦ f y s) x)
      (fderiv ℝ (fderiv ℝ u) (x, t) (0, 1) (1, 0)) t := by
    have h := ((ContinuousLinearMap.apply ℝ F ((1, 0) : ℝ × ℝ)).hasFDerivAt.comp (x, t)
      hdf.hasFDerivAt).comp_hasDerivAt t ((hasDerivAt_const t x).prodMk (hasDerivAt_id' t))
    exact h.congr_of_eventuallyEq ((ht.eventually hdfx).mono fun _ h ↦ h.deriv)
  have hd2 : HasDerivAt (fun y ↦ deriv (fun s ↦ f y s) t)
      (fderiv ℝ (fderiv ℝ u) (x, t) (1, 0) (0, 1)) x := by
    have h := ((ContinuousLinearMap.apply ℝ F ((0, 1) : ℝ × ℝ)).hasFDerivAt.comp (x, t)
      hdf.hasFDerivAt).comp_hasDerivAt x ((hasDerivAt_id' x).prodMk (hasDerivAt_const x t))
    exact h.congr_of_eventuallyEq ((hx.eventually hdft).mono fun _ h ↦ h.deriv)
  refine ⟨(ht.eventually hdfx).mono fun _ h ↦ h.differentiableAt,
    (hx.eventually hdft).mono fun _ h ↦ h.differentiableAt, hd1.differentiableAt,
    hd2.differentiableAt, ?_⟩
  rw [hd1.deriv, hd2.deriv, (hf.isSymmSndFDerivAt (by simp)).eq (0, 1) (1, 0)]

private lemma entrywiseDeriv_inv_of_mul_eq_one {ι 𝕜' : Type*} [Fintype ι] [DecidableEq ι]
    [NormedCommRing 𝕜'] [NormedAlgebra ℝ 𝕜'] {M Minv : ℝ → Matrix ι ι 𝕜'} {t : ℝ}
    (hM : ∀ i j, DifferentiableAt ℝ (fun s ↦ M s i j) t)
    (hMinv : ∀ i j, DifferentiableAt ℝ (fun s ↦ Minv s i j) t)
    (hl : ∀ᶠ s in 𝓝 t, Minv s * M s = 1) (hr : M t * Minv t = 1) :
    entrywiseDeriv Minv t = -(Minv t * entrywiseDeriv M t * Minv t) := by
  have hzero : HasEntryDerivAt (fun s ↦ Minv s * M s) 0 t := hasEntryDerivAt_iff.mpr fun i j ↦
    (hasDerivAt_const t ((1 : Matrix ι ι 𝕜') i j)).congr_of_eventuallyEq
      (hl.mono fun s hs ↦ congrFun (congrFun hs i) j)
  have hsum := ((hasEntryDerivAt_entrywiseDeriv hMinv).mul
    (hasEntryDerivAt_entrywiseDeriv hM)).entrywiseDeriv_eq.symm.trans hzero.entrywiseDeriv_eq
  rw [← mul_one (entrywiseDeriv Minv t), ← hr, ← mul_assoc, eq_neg_of_add_eq_zero_left hsum]
  simp

private lemma differentiableAt_matrix_det_real {X ι : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [Fintype ι] [DecidableEq ι] {A : X → Matrix ι ι ℝ} {t : X}
    (hA : ∀ i j, DifferentiableAt ℝ (fun s ↦ A s i j) t) :
    DifferentiableAt ℝ (fun s ↦ (A s).det) t := by
  simp_rw [Matrix.det_apply']; exact DifferentiableAt.fun_sum fun σ _ ↦
    (HasFDerivAt.finsetProd fun i _ ↦ (hA (σ i) i).hasFDerivAt).differentiableAt.const_mul _

private lemma matrix_inv_data {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : ℝ → ℝ → Matrix ι ι ℝ} {a b : ℝ}
    (hM : ∀ i j, ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ M p.1 p.2 i j) (a, b))
    (hunit : IsUnit (M a b)) :
    (∀ᶠ p : ℝ × ℝ in 𝓝 (a, b), (M p.1 p.2)⁻¹ * M p.1 p.2 = 1) ∧ M a b * (M a b)⁻¹ = 1 ∧
      (∀ i j, DifferentiableAt ℝ (fun y ↦ (M y b)⁻¹ i j) a) ∧
      (∀ i j, DifferentiableAt ℝ (fun s ↦ (M a s)⁻¹ i j) b) := by
  have hu : IsUnit (M a b).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hmc := fun i j ↦ scalar_mixed_deriv_comm (f := fun y s ↦ M y s i j) (hM i j)
  have hinv (A : ℝ → Matrix ι ι ℝ) (t : ℝ) (hA : ∀ i j, DifferentiableAt ℝ (fun s ↦ A s i j) t)
      (hdet : (A t).det ≠ 0) (i j : ι) : DifferentiableAt ℝ (fun s ↦ (A s)⁻¹ i j) t := by
    have hd := differentiableAt_matrix_det_real hA
    refine ((hd.inv hdet).mul (differentiableAt_matrix_det_real (A := fun s ↦
      (A s).updateRow j (Pi.single i 1)) fun k l ↦ ?_)).congr_of_eventuallyEq ?_
    · by_cases hkj : k = j <;> simp [hkj, Matrix.updateRow_ne, differentiableAt_const, hA]
    · filter_upwards [hd.continuousAt.eventually_ne hdet] with s hs
      rw [Matrix.nonsing_inv_apply _ (isUnit_iff_ne_zero.mpr hs), Matrix.smul_apply,
        smul_eq_mul, Matrix.adjugate_apply]; simp [IsUnit.unit_spec]
  exact ⟨((differentiableAt_matrix_det_real (A := fun p : ℝ × ℝ ↦ M p.1 p.2) fun i j ↦
    (hM i j).differentiableAt (by simp)).continuousAt.eventually_ne hu.ne_zero).mono fun _ h ↦
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h), Matrix.mul_nonsing_inv _ hu,
    hinv (fun y ↦ M y b) a (fun i j ↦ (hmc i j).1.self_of_nhds) hu.ne_zero,
    hinv (fun s ↦ M a s) b (fun i j ↦ (hmc i j).2.1.self_of_nhds) hu.ne_zero⟩

/-! ### 1. 2D Hodge Star Operator -/

section
variable {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]
/-- Additivity of the 2D Hodge star operator. -/
theorem hodgeStar2D_add (lam : R) (ω₁ ω₂ : E × E) :
    hodgeStar2D lam (ω₁ + ω₂) = hodgeStar2D lam ω₁ + hodgeStar2D lam ω₂ := by
  ext <;> [simp [hodgeStar2D_def]; (simp [hodgeStar2D_def, smul_add]; abel)]
/-- The 2D Hodge star maps `0` to `0`. -/
@[simp] theorem hodgeStar2D_zero (lam : R) : hodgeStar2D lam (0 : E × E) = 0 := by
  ext <;> simp [hodgeStar2D_def]
/-- Subtraction compatibility of the 2D Hodge star operator. -/
theorem hodgeStar2D_sub (lam : R) (ω₁ ω₂ : E × E) :
    hodgeStar2D lam (ω₁ - ω₂) = hodgeStar2D lam ω₁ - hodgeStar2D lam ω₂ := by
  ext <;> [simp [hodgeStar2D_def]; (simp [hodgeStar2D_def, sub_eq_add_neg]; abel)]
/-- Double-application identity for the 2D Hodge star: `(⋆)^2 = -lam • id`. -/
theorem hodgeStar2D_hodgeStar2D (lam : R) (ω : E × E) :
    hodgeStar2D lam (hodgeStar2D lam ω) = -(lam • ω) := by ext <;> simp [hodgeStar2D_def]
/-- Euclidean (`lam = 1`) specialization: `(⋆)^2 = -id`. -/
theorem hodgeStar2D_hodgeStar2D_one (ω : E × E) :
    hodgeStar2D (1 : R) (hodgeStar2D (1 : R) ω) = -ω := by simp [hodgeStar2D_hodgeStar2D]
/-- Lorentzian (`lam = -1`) specialization: `(⋆)^2 = id`. -/
theorem hodgeStar2D_hodgeStar2D_neg_one (ω : E × E) :
    hodgeStar2D (-1 : R) (hodgeStar2D (-1 : R) ω) = ω := by simp [hodgeStar2D_hodgeStar2D]
end
/-- Scalar-multiplication equivariance of the 2D Hodge star over a commutative ring. -/
theorem hodgeStar2D_smul {R E : Type*} [CommRing R] [AddCommGroup E] [Module R E] (lam c : R)
    (ω : E × E) : hodgeStar2D lam (c • ω) = c • hodgeStar2D lam ω := by
  ext <;> simp [hodgeStar2D_def, smul_comm lam c]

/-! ### 2. Maurer–Cartan Zero-Curvature, Variation, and Covariant Divergence -/

/-- Maurer–Cartan zero-curvature identity `∂_ρ A_v - ∂_v A_ρ + [A_ρ, A_v] = 0`. -/
theorem curvature2D_maurerCartan {ι 𝕜' : Type*} [Fintype ι] [DecidableEq ι] [NormedCommRing 𝕜']
    [NormedAlgebra ℝ 𝕜'] {M Minv : ℝ → ℝ → Matrix ι ι 𝕜'} {ρ v : ℝ}
    (hM : ∀ i j, ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ M p.1 p.2 i j) (ρ, v))
    (hMinv_ρ : ∀ i j, DifferentiableAt ℝ (fun y ↦ Minv y v i j) ρ)
    (hMinv_v : ∀ i j, DifferentiableAt ℝ (fun s ↦ Minv ρ s i j) v)
    (hl : ∀ᶠ p : ℝ × ℝ in 𝓝 (ρ, v), Minv p.1 p.2 * M p.1 p.2 = 1) (hr : M ρ v * Minv ρ v = 1) :
    let A_ρ := fun y s ↦ Minv y s * entrywiseDeriv (fun x ↦ M x s) y
    let A_v := fun y s ↦ Minv y s * entrywiseDeriv (fun z ↦ M y z) s
    curvature2D (A_ρ ρ v) (A_v ρ v)
      (entrywiseDeriv (fun y ↦ A_v y v) ρ) (entrywiseDeriv (fun s ↦ A_ρ ρ s) v) = 0 := by
  intro A_ρ A_v
  have hmc := fun i j ↦ scalar_mixed_deriv_comm (f := fun y s ↦ M y s i j) (hM i j)
  have hd_Av_ρ : entrywiseDeriv (fun y ↦ A_v y v) ρ = entrywiseDeriv (fun y ↦ Minv y v) ρ *
      entrywiseDeriv (fun s ↦ M ρ s) v + Minv ρ v * entrywiseDeriv
      (fun y ↦ entrywiseDeriv (fun s ↦ M y s) v) ρ := entrywiseDeriv_mul hMinv_ρ
    fun i j ↦ by simpa [entrywiseDeriv_apply] using (hmc i j).2.2.2.1
  have hd_Aρ_v : entrywiseDeriv (fun s ↦ A_ρ ρ s) v = entrywiseDeriv (fun s ↦ Minv ρ s) v *
      entrywiseDeriv (fun y ↦ M y v) ρ + Minv ρ v * entrywiseDeriv
      (fun s ↦ entrywiseDeriv (fun y ↦ M y s) ρ) v := entrywiseDeriv_mul hMinv_v
    fun i j ↦ by simpa [entrywiseDeriv_apply] using (hmc i j).2.2.1
  have hd_Minv_ρ := entrywiseDeriv_inv_of_mul_eq_one (fun i j ↦ (hmc i j).1.self_of_nhds)
    hMinv_ρ ((continuousAt_id.prodMk continuousAt_const).tendsto.eventually hl) hr
  have hd_Minv_v := entrywiseDeriv_inv_of_mul_eq_one (fun i j ↦ (hmc i j).2.1.self_of_nhds)
    hMinv_v ((continuousAt_const.prodMk continuousAt_id).tendsto.eventually hl) hr
  have hcomm : entrywiseDeriv (fun s ↦ entrywiseDeriv (fun y ↦ M y s) ρ) v =
      entrywiseDeriv (fun y ↦ entrywiseDeriv (fun s ↦ M y s) v) ρ :=
    Matrix.ext fun i j ↦ by simp only [entrywiseDeriv_apply]; exact (hmc i j).2.2.2.2
  rw [curvature2D_def, adCommutator_apply, hd_Av_ρ, hd_Aρ_v, hd_Minv_ρ, hd_Minv_v, hcomm]
  simp only [A_ρ, A_v, Matrix.neg_mul, mul_assoc]; abel
/-- Maurer–Cartan zero-curvature identity using `(M ρ v)⁻¹` for `ℝ`-valued matrices. -/
theorem curvature2D_maurerCartan_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : ℝ → ℝ → Matrix ι ι ℝ} {ρ v : ℝ}
    (hM : ∀ i j, ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ M p.1 p.2 i j) (ρ, v)) (hunit : IsUnit (M ρ v)) :
    let A_ρ := fun y s ↦ (M y s)⁻¹ * entrywiseDeriv (fun x ↦ M x s) y
    let A_v := fun y s ↦ (M y s)⁻¹ * entrywiseDeriv (fun z ↦ M y z) s
    curvature2D (A_ρ ρ v) (A_v ρ v)
      (entrywiseDeriv (fun y ↦ A_v y v) ρ) (entrywiseDeriv (fun s ↦ A_ρ ρ s) v) = 0 := by
  obtain ⟨hl, hr, hdρ, hdv⟩ := matrix_inv_data hM hunit
  exact curvature2D_maurerCartan (Minv := fun y s ↦ (M y s)⁻¹) hM hdρ hdv hl hr
/-- First-order Maurer–Cartan variation identity `δA_x = ∂_x η + [A_x, η]`. -/
theorem variation_maurerCartan {ι 𝕜' : Type*} [Fintype ι] [DecidableEq ι] [NormedCommRing 𝕜']
    [NormedAlgebra ℝ 𝕜'] {M Minv : ℝ → ℝ → Matrix ι ι 𝕜'} {s₀ x₀ : ℝ}
    (hM : ∀ i j, ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ M p.1 p.2 i j) (s₀, x₀))
    (hMinv_s : ∀ i j, DifferentiableAt ℝ (fun s ↦ Minv s x₀ i j) s₀)
    (hMinv_x : ∀ i j, DifferentiableAt ℝ (fun x ↦ Minv s₀ x i j) x₀)
    (hl : ∀ᶠ p : ℝ × ℝ in 𝓝 (s₀, x₀), Minv p.1 p.2 * M p.1 p.2 = 1)
    (hr : M s₀ x₀ * Minv s₀ x₀ = 1) :
    let A := fun s x ↦ Minv s x * entrywiseDeriv (fun y ↦ M s y) x
    let η := fun x ↦ Minv s₀ x * entrywiseDeriv (fun s ↦ M s x) s₀
    entrywiseDeriv (fun s ↦ A s x₀) s₀ = entrywiseDeriv η x₀ + adCommutator (A s₀ x₀) (η x₀) := by
  have hzc := curvature2D_maurerCartan (M := fun x s ↦ M s x) (Minv := fun x s ↦ Minv s x)
    (fun i j ↦ (hM i j).comp (x₀, s₀) (contDiffAt_snd.prodMk contDiffAt_fst)) hMinv_x hMinv_s
    (((continuousAt_snd (p := (x₀, s₀))).prodMk continuousAt_fst).tendsto.eventually hl) hr
  dsimp only at hzc; rw [curvature2D_def, sub_add_eq_add_sub, sub_eq_zero] at hzc; exact hzc.symm
/-- Variation identity specialized to `M⁻¹` for `ℝ`-valued matrices. -/
theorem variation_maurerCartan_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : ℝ → ℝ → Matrix ι ι ℝ} {s₀ x₀ : ℝ}
    (hM : ∀ i j, ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ M p.1 p.2 i j) (s₀, x₀))
    (hunit : IsUnit (M s₀ x₀)) :
    let A := fun s x ↦ (M s x)⁻¹ * entrywiseDeriv (fun y ↦ M s y) x
    let η := fun x ↦ (M s₀ x)⁻¹ * entrywiseDeriv (fun s ↦ M s x) s₀
    entrywiseDeriv (fun s ↦ A s x₀) s₀ = entrywiseDeriv η x₀ + adCommutator (A s₀ x₀) (η x₀) := by
  obtain ⟨hl, hr, hds, hdx⟩ := matrix_inv_data hM hunit
  exact variation_maurerCartan (Minv := fun s x ↦ (M s x)⁻¹) hM hds hdx hl hr
/-- The `(dv ∧ dρ)` exterior derivative of `rhot ⋆ A` equals `rhot • divCurrent2D`. -/
theorem extDeriv2D_hodgeStar2D_smul {ι : Type*} (lam : ℝ) {rhot : ℝ → ℝ → ℝ}
    {A_ρ A_v : ℝ → ℝ → Matrix ι ι ℝ} {ρ v : ℝ} (hr_ρ : DifferentiableAt ℝ (fun x ↦ rhot x v) ρ)
    (hr_v : DifferentiableAt ℝ (rhot ρ) v)
    (hAρ : ∀ i j, DifferentiableAt ℝ (fun x ↦ A_ρ x v i j) ρ)
    (hAv : ∀ i j, DifferentiableAt ℝ (fun y ↦ A_v ρ y i j) v) (hr0 : rhot ρ v ≠ 0) :
    let ω := fun x y ↦ rhot x y • hodgeStar2D lam (A_ρ x y, A_v x y)
    entrywiseDeriv (fun y ↦ (ω ρ y).1) v - entrywiseDeriv (fun x ↦ (ω x v).2) ρ =
      rhot ρ v • divCurrent2D lam (rhot ρ v) (deriv (fun x ↦ rhot x v) ρ) (deriv (rhot ρ) v)
        (A_ρ ρ v) (A_v ρ v) (entrywiseDeriv (fun x ↦ A_ρ x v) ρ) (entrywiseDeriv (A_v ρ) v) := by
  intro ω
  have h1 : entrywiseDeriv (fun y ↦ (ω ρ y).1) v = deriv (rhot ρ) v • A_v ρ v +
      rhot ρ v • entrywiseDeriv (A_v ρ) v := by
    simp only [ω, Prod.smul_fst, hodgeStar2D_fst]; exact entrywiseDeriv_smul hr_v hAv
  have h2 : entrywiseDeriv (fun x ↦ (ω x v).2) ρ = -(lam • (deriv (fun x ↦ rhot x v) ρ •
      A_ρ ρ v + rhot ρ v • entrywiseDeriv (fun x ↦ A_ρ x v) ρ)) := by
    rw [show (fun x ↦ (ω x v).2) = fun x ↦ -(lam • (rhot x v • A_ρ x v)) from funext fun x ↦ by
        simp only [ω, Prod.smul_snd, hodgeStar2D_snd, smul_neg]; rw [smul_comm],
      entrywiseDeriv_neg, entrywiseDeriv_const_smul lam fun i j ↦
        by simpa only [Matrix.smul_apply, smul_eq_mul] using hr_ρ.fun_mul (hAρ i j),
      entrywiseDeriv_smul hr_ρ hAρ]
  rw [h1, h2, divCurrent2D_def, sub_neg_eq_add]
  ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; field_simp [hr0]; ring

/-! ### 3. Scalar Contraction Identity and 2D Flat-Metric EOM Solvability -/
/-- Scalar target-space trace contraction: `(1/2) Tr(rhotG * A_μ) = ∑ I, dV I * dΦ I`. -/
theorem scalar_contraction_trace_eq {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι]
    (D : κ → Matrix ι ι ℝ) (f Tinv : Matrix κ κ ℝ) (dΦ dV : κ → ℝ)
    (hT : Tinv * (f * Matrix.of fun K L ↦ (1 / 2 : ℝ) * (D K * D L).trace) = 1) :
    let A_μ := ∑ I, ∑ J, (dΦ I * f I J) • D J
    let rhotG := ∑ I, ∑ L, (Tinv L I * dV I) • D L
    (1 / 2 : ℝ) * (rhotG * A_μ).trace = ∑ I, dV I * dΦ I := by
  intro A_μ rhotG
  have hTTinv := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl κ)).mpr hT
  calc (1 / 2 : ℝ) * (rhotG * A_μ).trace
      = ∑ I, ∑ I', dV I * dΦ I' *
          ((f * Matrix.of fun K L ↦ (1 / 2 : ℝ) * (D K * D L).trace) * Tinv) I' I := by
        simp only [rhotG, A_μ, Finset.sum_mul, Matrix.trace_sum]
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun I _ ↦ ?_
        simp only [Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_sum,
          Matrix.trace_smul, smul_eq_mul, Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun I' _ ↦ Finset.sum_congr rfl fun L _ ↦
          Finset.sum_congr rfl fun J _ ↦ by rw [Matrix.trace_mul_comm (D L) (D J)]; ring
    _ = ∑ I, dV I * dΦ I :=
        Finset.sum_congr rfl fun I _ ↦ by rw [hTTinv]; simp [Matrix.one_apply]
private lemma contDiffAt_partialRho {f : ℝ → ℝ → ℝ} {n : ℕ} {ρ v : ℝ}
    (hf : ContDiffAt ℝ (n + 1 : ℕ) (Function.uncurry f) (ρ, v)) :
    ContDiffAt ℝ (n : ℕ) (fun p : ℝ × ℝ ↦ partialRho f p.1 p.2) (ρ, v) := by
  let u := Function.uncurry f
  have h1 : ContDiffAt ℝ (n : ℕ) (fun p : ℝ × ℝ ↦ fderiv ℝ u p ((1 : ℝ), (0 : ℝ))) (ρ, v) :=
    (hf.fderiv_right (m := (n : WithTop ℕ∞)) le_rfl).clm_apply contDiffAt_const
  have hu_ev : ∀ᶠ p in 𝓝 (ρ, v), DifferentiableAt ℝ u p :=
    (hf.eventually (by simp)).mono fun p hp ↦ hp.differentiableAt (by simp)
  simp only [partialRho_def]
  refine h1.congr_of_eventuallyEq (hu_ev.mono fun p hp ↦ ?_)
  have hl : HasDerivAt (fun x ↦ f x p.2) (fderiv ℝ u p (1, 0)) p.1 := by
    simpa [Function.comp_def, u] using
      hp.hasFDerivAt.comp_hasDerivAt p.1 ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2))
  exact hl.deriv

private lemma contDiffAt_partialV {f : ℝ → ℝ → ℝ} {n : ℕ} {ρ v : ℝ}
    (hf : ContDiffAt ℝ (n + 1 : ℕ) (Function.uncurry f) (ρ, v)) :
    ContDiffAt ℝ (n : ℕ) (fun p : ℝ × ℝ ↦ partialV f p.1 p.2) (ρ, v) := by
  let u := Function.uncurry f
  have h1 : ContDiffAt ℝ (n : ℕ) (fun p : ℝ × ℝ ↦ fderiv ℝ u p ((0 : ℝ), (1 : ℝ))) (ρ, v) :=
    (hf.fderiv_right (m := (n : WithTop ℕ∞)) le_rfl).clm_apply contDiffAt_const
  have hu_ev : ∀ᶠ p in 𝓝 (ρ, v), DifferentiableAt ℝ u p :=
    (hf.eventually (by simp)).mono fun p hp ↦ hp.differentiableAt (by simp)
  simp only [partialV_def]
  refine h1.congr_of_eventuallyEq (hu_ev.mono fun p hp ↦ ?_)
  have hl : HasDerivAt (fun y ↦ f p.1 y) (fderiv ℝ u p (0, 1)) p.2 := by
    simpa [Function.comp_def, u] using
      hp.hasFDerivAt.comp_hasDerivAt p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2))
  exact hl.deriv

private lemma differentiableAt_partial_dirs {f : ℝ → ℝ → ℝ} {ρ v : ℝ}
    (hf : ContDiffAt ℝ 1 (Function.uncurry f) (ρ, v)) :
    HasDerivAt (fun x ↦ f x v) (partialRho f ρ v) ρ ∧
      HasDerivAt (fun y ↦ f ρ y) (partialV f ρ v) v := by
  have hd := hf.differentiableAt (by simp)
  have hρ : HasDerivAt (fun x ↦ f x v) (fderiv ℝ (Function.uncurry f) (ρ, v) (1, 0)) ρ := by
    simpa [Function.comp_def] using
      hd.hasFDerivAt.comp_hasDerivAt ρ ((hasDerivAt_id' ρ).prodMk (hasDerivAt_const ρ v))
  have hv : HasDerivAt (fun y ↦ f ρ y) (fderiv ℝ (Function.uncurry f) (ρ, v) (0, 1)) v := by
    simpa [Function.comp_def] using
      hd.hasFDerivAt.comp_hasDerivAt v ((hasDerivAt_const v ρ).prodMk (hasDerivAt_id' v))
  exact ⟨by rwa [partialRho_def, hρ.deriv], by rwa [partialV_def, hv.deriv]⟩

private lemma partial_comm {f : ℝ → ℝ → ℝ} {ρ v : ℝ}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (ρ, v)) :
    partialV (partialRho f) ρ v = partialRho (partialV f) ρ v := by
  simp only [partialRho_def, partialV_def]
  exact (scalar_mixed_deriv_comm hf).2.2.2.2

private lemma hasDerivAt_trace_mul {ι : Type*} [Fintype ι] {A B : ℝ → Matrix ι ι ℝ}
    {A' B' : Matrix ι ι ℝ} {t : ℝ}
    (hA : HasEntryDerivAt A A' t) (hB : HasEntryDerivAt B B' t) :
    HasDerivAt (fun s ↦ (A s * B s).trace) ((A' * B t + A t * B').trace) t := by
  have hprod := hA.mul hB
  simp only [Matrix.trace, Matrix.diag_apply]
  have hd : HasDerivAt (fun s ↦ ∑ i : ι, (A s * B s) i i)
      (∑ i : ι, (A' * B t + A t * B') i i) t :=
    HasDerivAt.fun_sum fun i _ ↦ (hasEntryDerivAt_iff.mp hprod) i i
  exact hd

private lemma hasEntryDerivAt_maurerCartan_currents {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : ℝ → ℝ → Matrix ι ι ℝ} {ρ v : ℝ}
    (hM : ∀ i j, ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ M p.1 p.2 i j) (ρ, v))
    (hunit : IsUnit (M ρ v)) :
    let A_ρ := fun x y ↦ (M x y)⁻¹ * matPartialRho M x y
    let A_v := fun x y ↦ (M x y)⁻¹ * matPartialV M x y
    (∀ i j, DifferentiableAt ℝ (fun x ↦ A_ρ x v i j) ρ) ∧
      (∀ i j, DifferentiableAt ℝ (fun y ↦ A_ρ ρ y i j) v) ∧
      (∀ i j, DifferentiableAt ℝ (fun x ↦ A_v x v i j) ρ) ∧
      (∀ i j, DifferentiableAt ℝ (fun y ↦ A_v ρ y i j) v) := by
  intro A_ρ A_v
  obtain ⟨_, _, hdMinv_ρ, hdMinv_v⟩ := matrix_inv_data hM hunit
  have hMρ_cd : ∀ i j,
      ContDiffAt ℝ 1 (Function.uncurry fun x y ↦ matPartialRho M x y i j) (ρ, v) :=
    fun i j ↦ (contDiffAt_partialRho (f := fun x y ↦ M x y i j) (n := 1)
      (hM i j)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun p ↦ by
        simp [Function.uncurry, matPartialRho_def, entrywiseDeriv_apply, partialRho_def])
  have hMv_cd : ∀ i j,
      ContDiffAt ℝ 1 (Function.uncurry fun x y ↦ matPartialV M x y i j) (ρ, v) :=
    fun i j ↦ (contDiffAt_partialV (f := fun x y ↦ M x y i j) (n := 1)
      (hM i j)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun p ↦ by
        simp [Function.uncurry, matPartialV_def, entrywiseDeriv_apply, partialV_def])
  have hMρ_ρ : ∀ i j, DifferentiableAt ℝ (fun x ↦ matPartialRho M x v i j) ρ := fun i j ↦
    (differentiableAt_partial_dirs (hMρ_cd i j)).1.differentiableAt
  have hMρ_v : ∀ i j, DifferentiableAt ℝ (fun y ↦ matPartialRho M ρ y i j) v := fun i j ↦
    (differentiableAt_partial_dirs (hMρ_cd i j)).2.differentiableAt
  have hMv_ρ : ∀ i j, DifferentiableAt ℝ (fun x ↦ matPartialV M x v i j) ρ := fun i j ↦
    (differentiableAt_partial_dirs (hMv_cd i j)).1.differentiableAt
  have hMv_v : ∀ i j, DifferentiableAt ℝ (fun y ↦ matPartialV M ρ y i j) v := fun i j ↦
    (differentiableAt_partial_dirs (hMv_cd i j)).2.differentiableAt
  have hmul_ρ (P Q : ℝ → Matrix ι ι ℝ)
      (hP : ∀ i j, DifferentiableAt ℝ (fun x ↦ P x i j) ρ)
      (hQ : ∀ i j, DifferentiableAt ℝ (fun x ↦ Q x i j) ρ) (i j : ι) :
      DifferentiableAt ℝ (fun x ↦ (P x * Q x) i j) ρ := by
    simp only [Matrix.mul_apply]
    exact DifferentiableAt.fun_sum fun k _ ↦ (hP i k).mul (hQ k j)
  have hmul_v (P Q : ℝ → Matrix ι ι ℝ)
      (hP : ∀ i j, DifferentiableAt ℝ (fun y ↦ P y i j) v)
      (hQ : ∀ i j, DifferentiableAt ℝ (fun y ↦ Q y i j) v) (i j : ι) :
      DifferentiableAt ℝ (fun y ↦ (P y * Q y) i j) v := by
    simp only [Matrix.mul_apply]
    exact DifferentiableAt.fun_sum fun k _ ↦ (hP i k).mul (hQ k j)
  exact ⟨hmul_ρ (fun x ↦ (M x v)⁻¹) (fun x ↦ matPartialRho M x v) hdMinv_ρ hMρ_ρ,
    hmul_v (fun y ↦ (M ρ y)⁻¹) (fun y ↦ matPartialRho M ρ y) hdMinv_v hMρ_v,
    hmul_ρ (fun x ↦ (M x v)⁻¹) (fun x ↦ matPartialV M x v) hdMinv_ρ hMv_ρ,
    hmul_v (fun y ↦ (M ρ y)⁻¹) (fun y ↦ matPartialV M ρ y) hdMinv_v hMv_v⟩

/-- Linear combination showing `eqRhoRho + lam * eqVV` is a multiple of `eqRhot`. -/
theorem flatFieldEqs2D_eqRhoRho_add_mul_eqVV {ι : Type*} [Fintype ι] {lam : ℝ}
    (hlam : lam ^ 2 = 1) (rhot rhot_ρ rhot_v rhot_ρρ rhot_vv S_ρ S_v calV : ℝ)
    (A_ρ A_v : Matrix ι ι ℝ) :
    (rhot_ρ * S_ρ - lam * rhot_v * S_v + 2 * lam * rhot_vv -
      (1 / 4 : ℝ) * rhot * (A_ρ * A_ρ - lam • (A_v * A_v)).trace + lam * calV) +
    lam * (rhot_v * S_v - lam * rhot_ρ * S_ρ + 2 * lam * rhot_ρρ -
      (1 / 4 : ℝ) * rhot * (A_v * A_v - lam • (A_ρ * A_ρ)).trace + calV) =
    2 * lam * (lam * rhot_ρρ + rhot_vv + calV) := by
  simp only [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
  linear_combination (-rhot_ρ * S_ρ + (1 / 4 : ℝ) * rhot * (A_ρ * A_ρ).trace) * hlam

/-- The `(v, v)` Einstein equation follows from `eqRhot` and `eqRhoRho` when `lam ^ 2 = 1`. -/
theorem FlatFieldEqs2D.eqVV_of_independent {ι : Type*} [Fintype ι] {lam : ℝ} (hlam : lam ^ 2 = 1)
    {rhot twoSigma calV : ℝ → ℝ → ℝ} {A_ρ A_v : ℝ → ℝ → Matrix ι ι ℝ} {ρ v : ℝ}
    (heqRhot :
      lam * partialRho (partialRho rhot) ρ v + partialV (partialV rhot) ρ v = -calV ρ v)
    (heqRhoRho :
      partialRho rhot ρ v * partialRho twoSigma ρ v -
          lam * partialV rhot ρ v * partialV twoSigma ρ v +
          2 * lam * partialV (partialV rhot) ρ v -
          (1 / 4 : ℝ) * rhot ρ v * (A_ρ ρ v * A_ρ ρ v - lam • (A_v ρ v * A_v ρ v)).trace +
          lam * calV ρ v = 0) :
    partialV rhot ρ v * partialV twoSigma ρ v -
        lam * partialRho rhot ρ v * partialRho twoSigma ρ v +
        2 * lam * partialRho (partialRho rhot) ρ v -
        (1 / 4 : ℝ) * rhot ρ v * (A_v ρ v * A_v ρ v - lam • (A_ρ ρ v * A_ρ ρ v)).trace +
        calV ρ v = 0 := by
  have hcomb := flatFieldEqs2D_eqRhoRho_add_mul_eqVV hlam
    (rhot ρ v) (partialRho rhot ρ v) (partialV rhot ρ v)
    (partialRho (partialRho rhot) ρ v) (partialV (partialV rhot) ρ v)
    (partialRho twoSigma ρ v) (partialV twoSigma ρ v) (calV ρ v) (A_ρ ρ v) (A_v ρ v)
  rw [heqRhoRho, show lam * partialRho (partialRho rhot) ρ v +
      partialV (partialV rhot) ρ v + calV ρ v = 0 by linarith, zero_add, mul_zero] at hcomb
  linear_combination lam * hcomb - (partialV rhot ρ v * partialV twoSigma ρ v -
    lam * partialRho rhot ρ v * partialRho twoSigma ρ v +
    2 * lam * partialRho (partialRho rhot) ρ v -
    (1 / 4 : ℝ) * rhot ρ v * (A_v ρ v * A_v ρ v - lam • (A_ρ ρ v * A_ρ ρ v)).trace +
    calV ρ v) * hlam

/-- Construct a full `FlatFieldEqs2D` witness from the four independent field equations and
`rhot ρ v ≠ 0`. -/
theorem FlatFieldEqs2D.of_independent {ι : Type*} [Fintype ι] {lam : ℝ} (hlam : lam ^ 2 = 1)
    {rhot twoSigma calV : ℝ → ℝ → ℝ} {A_ρ A_v : ℝ → ℝ → Matrix ι ι ℝ} {ρ v : ℝ}
    (hr0 : rhot ρ v ≠ 0)
    (eqRhot :
      lam * partialRho (partialRho rhot) ρ v + partialV (partialV rhot) ρ v = -calV ρ v)
    (eqSigma :
      lam * partialRho (partialRho twoSigma) ρ v + partialV (partialV twoSigma) ρ v =
        -(1 / 4 : ℝ) * (lam • (A_ρ ρ v * A_ρ ρ v) + A_v ρ v * A_v ρ v).trace -
          calV ρ v / rhot ρ v)
    (eqRhoRho :
      partialRho rhot ρ v * partialRho twoSigma ρ v -
          lam * partialV rhot ρ v * partialV twoSigma ρ v +
          2 * lam * partialV (partialV rhot) ρ v -
          (1 / 4 : ℝ) * rhot ρ v * (A_ρ ρ v * A_ρ ρ v - lam • (A_v ρ v * A_v ρ v)).trace +
          lam * calV ρ v = 0)
    (eqRhoV :
      partialRho rhot ρ v * partialV twoSigma ρ v +
          partialV rhot ρ v * partialRho twoSigma ρ v -
          2 * partialRho (partialV rhot) ρ v -
          (1 / 2 : ℝ) * rhot ρ v * (A_ρ ρ v * A_v ρ v).trace = 0) :
    FlatFieldEqs2D lam rhot twoSigma calV A_ρ A_v ρ v :=
  ⟨hr0, eqRhot, eqSigma, eqRhoRho, FlatFieldEqs2D.eqVV_of_independent hlam eqRhot eqRhoRho, eqRhoV⟩

private lemma trace_eq_of_curvature2D_zero {ι : Type*} [Fintype ι]
    {A_ρ A_v A_v_ρ A_ρ_v : Matrix ι ι ℝ} (hF : curvature2D A_ρ A_v A_v_ρ A_ρ_v = 0) :
    (A_ρ * A_v_ρ).trace = (A_ρ * A_ρ_v).trace ∧ (A_v * A_ρ_v).trace = (A_v * A_v_ρ).trace := by
  rw [curvature2D_def, adCommutator_apply] at hF
  have hsub : A_v_ρ = A_ρ_v + A_v * A_ρ - A_ρ * A_v := by rw [← sub_eq_zero, ← hF]; abel
  refine ⟨?_, ?_⟩
  · rw [hsub, mul_sub, mul_add, Matrix.trace_sub, Matrix.trace_add,
      Matrix.trace_mul_comm A_ρ (A_v * A_ρ), mul_assoc, Matrix.trace_mul_comm A_v _, ← mul_assoc]
    ring
  · symm; rw [hsub, mul_sub, mul_add, Matrix.trace_sub, Matrix.trace_add,
      Matrix.trace_mul_comm A_v (A_ρ * A_v), mul_assoc, Matrix.trace_mul_comm A_ρ _, ← mul_assoc]
    ring

private lemma divCurrent2D_mul_trace {ι : Type*} [Fintype ι] {lam rhot rhot_ρ rhot_v : ℝ}
    {A_ρ A_v A_ρ_ρ A_v_v G X : Matrix ι ι ℝ} (hr0 : rhot ≠ 0)
    (hdiv : divCurrent2D lam rhot rhot_ρ rhot_v A_ρ A_v A_ρ_ρ A_v_v = G) :
    rhot * (G * X).trace = lam * rhot * (A_ρ_ρ * X).trace + rhot * (A_v_v * X).trace +
      lam * rhot_ρ * (A_ρ * X).trace + rhot_v * (A_v * X).trace := by
  rw [← hdiv, divCurrent2D_def]
  simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
  field_simp [hr0]

/-- `ρ`-solvability `(1677)` derived directly by differentiating the 2D flat field equations
for `C³` metric/dilaton fields `(rhot, twoSigma)` and `C²` coset matrix `M` (`A_μ = M⁻¹ ∂_μ M`)
and composing with `curvature2D_maurerCartan_inv`. -/
theorem solvability_rho {ι : Type*} [Fintype ι] [DecidableEq ι] {lam : ℝ} (hlam : lam ^ 2 = 1)
    {rhot twoSigma calV : ℝ → ℝ → ℝ} {M : ℝ → ℝ → Matrix ι ι ℝ} {G : Matrix ι ι ℝ}
    {calV_ρ : ℝ} {ρ v : ℝ}
    (hrhot : ContDiffAt ℝ 3 (Function.uncurry rhot) (ρ, v))
    (hS : ContDiffAt ℝ 3 (Function.uncurry twoSigma) (ρ, v))
    (hM : ∀ i j, ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ M p.1 p.2 i j) (ρ, v))
    (hunit : IsUnit (M ρ v)) (hcalV_ρ : HasDerivAt (fun x ↦ calV x v) calV_ρ ρ)
    (heqs : let A_ρ := fun x y ↦ (M x y)⁻¹ * matPartialRho M x y
      let A_v := fun x y ↦ (M x y)⁻¹ * matPartialV M x y
      ∀ᶠ p : ℝ × ℝ in 𝓝 (ρ, v), FlatFieldEqs2D lam rhot twoSigma calV A_ρ A_v p.1 p.2)
    (hdiv : let A_ρ := fun x y ↦ (M x y)⁻¹ * matPartialRho M x y
      let A_v := fun x y ↦ (M x y)⁻¹ * matPartialV M x y
      divCurrent2D lam (rhot ρ v) (partialRho rhot ρ v) (partialV rhot ρ v)
        (A_ρ ρ v) (A_v ρ v) (matPartialRho A_ρ ρ v) (matPartialV A_v ρ v) = G) :
    (partialRho rhot ρ v / rhot ρ v + partialRho twoSigma ρ v) * calV ρ v =
      calV_ρ - (1 / 2 : ℝ) * rhot ρ v * (G * ((M ρ v)⁻¹ * matPartialRho M ρ v)).trace := by
  dsimp only at heqs hdiv
  set A_ρ := fun x y ↦ (M x y)⁻¹ * matPartialRho M x y
  set A_v := fun x y ↦ (M x y)⁻¹ * matPartialV M x y
  have hr2 : ContDiffAt ℝ 2 (Function.uncurry rhot) (ρ, v) := hrhot.of_le (by norm_num)
  have hS2 : ContDiffAt ℝ 2 (Function.uncurry twoSigma) (ρ, v) := hS.of_le (by norm_num)
  have hr_ρ_cd : ContDiffAt ℝ 2 (Function.uncurry (partialRho rhot)) (ρ, v) :=
    contDiffAt_partialRho (n := 2) hrhot
  have hr_v_cd : ContDiffAt ℝ 2 (Function.uncurry (partialV rhot)) (ρ, v) :=
    contDiffAt_partialV (n := 2) hrhot
  have hS_ρ_cd : ContDiffAt ℝ 2 (Function.uncurry (partialRho twoSigma)) (ρ, v) :=
    contDiffAt_partialRho (n := 2) hS
  have hS_v_cd : ContDiffAt ℝ 2 (Function.uncurry (partialV twoSigma)) (ρ, v) :=
    contDiffAt_partialV (n := 2) hS
  have hr_vv_cd : ContDiffAt ℝ 1 (Function.uncurry (partialV (partialV rhot))) (ρ, v) :=
    contDiffAt_partialV (n := 1) hr_v_cd
  have hr_ρv_cd : ContDiffAt ℝ 1 (Function.uncurry (partialRho (partialV rhot))) (ρ, v) :=
    contDiffAt_partialRho (n := 1) hr_v_cd
  have hd_r := differentiableAt_partial_dirs (hr2.of_le (m := (1 : ℕ)) (by norm_num))
  have hd_rρ := differentiableAt_partial_dirs (hr_ρ_cd.of_le (m := (1 : ℕ)) (by norm_num))
  have hd_rv := differentiableAt_partial_dirs (hr_v_cd.of_le (m := (1 : ℕ)) (by norm_num))
  have hd_Sρ := differentiableAt_partial_dirs (hS_ρ_cd.of_le (m := (1 : ℕ)) (by norm_num))
  have hd_Sv := differentiableAt_partial_dirs (hS_v_cd.of_le (m := (1 : ℕ)) (by norm_num))
  have hd_rvv := (differentiableAt_partial_dirs hr_vv_cd).1
  have hd_rρv := (differentiableAt_partial_dirs hr_ρv_cd).2
  have hmc_rρv : partialRho (partialV rhot) ρ v = partialV (partialRho rhot) ρ v :=
    (partial_comm hr2).symm
  have hS_comm : partialV (partialRho twoSigma) ρ v = partialRho (partialV twoSigma) ρ v :=
    partial_comm hS2
  have hr_comm : partialRho (partialV (partialV rhot)) ρ v =
      partialV (partialRho (partialV rhot)) ρ v :=
    (partial_comm hr_v_cd).symm
  have hmc_eq_ρv : ∀ᶠ y in 𝓝 v,
      partialRho (partialV rhot) ρ y = partialV (partialRho rhot) ρ y := by
    have hr_v_ev : ∀ᶠ p in 𝓝 (ρ, v), ContDiffAt ℝ 2 (Function.uncurry rhot) p :=
      hr2.eventually (by simp)
    have ht : Filter.Tendsto (fun y : ℝ ↦ (ρ, y)) (𝓝 v) (𝓝 (ρ, v)) :=
      (continuousAt_const.prodMk continuousAt_id).tendsto
    exact (ht.eventually hr_v_ev).mono fun y hy ↦ (partial_comm hy).symm
  obtain ⟨hAρρ, hAρv, hAvρ, hAvv⟩ := hasEntryDerivAt_maurerCartan_currents hM hunit
  have hAρρ' : ∀ i j, DifferentiableAt ℝ (fun x ↦ A_ρ x v i j) ρ := hAρρ
  have hAρv' : ∀ i j, DifferentiableAt ℝ (fun y ↦ A_ρ ρ y i j) v := hAρv
  have hAvρ' : ∀ i j, DifferentiableAt ℝ (fun x ↦ A_v x v i j) ρ := hAvρ
  have hAvv' : ∀ i j, DifferentiableAt ℝ (fun y ↦ A_v ρ y i j) v := hAvv
  have hE3_ev : ∀ᶠ x in 𝓝 ρ,
      partialRho rhot x v * partialRho twoSigma x v -
        lam * partialV rhot x v * partialV twoSigma x v +
        2 * lam * partialV (partialV rhot) x v -
        (1 / 4 : ℝ) * rhot x v * (A_ρ x v * A_ρ x v - lam • (A_v x v * A_v x v)).trace +
        lam * calV x v = 0 :=
    (((continuous_id.prodMk continuous_const).continuousAt.tendsto).eventually heqs).mono
      fun _ h ↦ h.eqRhoRho
  have hE5_ev : ∀ᶠ y in 𝓝 v,
      partialRho rhot ρ y * partialV twoSigma ρ y +
        partialV rhot ρ y * partialRho twoSigma ρ y -
        2 * partialRho (partialV rhot) ρ y -
        (1 / 2 : ℝ) * rhot ρ y * (A_ρ ρ y * A_v ρ y).trace = 0 :=
    (((continuous_const.prodMk continuous_id).continuousAt.tendsto).eventually heqs).mono
      fun _ h ↦ h.eqRhoV
  have htr_Aρρ := hasDerivAt_trace_mul (hasEntryDerivAt_entrywiseDeriv hAρρ')
    (hasEntryDerivAt_entrywiseDeriv hAρρ')
  have htr_Avρ := hasDerivAt_trace_mul (hasEntryDerivAt_entrywiseDeriv hAvρ')
    (hasEntryDerivAt_entrywiseDeriv hAvρ')
  have htr_ρv_v := hasDerivAt_trace_mul (hasEntryDerivAt_entrywiseDeriv hAρv')
    (hasEntryDerivAt_entrywiseDeriv hAvv')
  have hE3_d : HasDerivAt (fun x ↦
      partialRho rhot x v * partialRho twoSigma x v -
        lam * partialV rhot x v * partialV twoSigma x v +
        2 * lam * partialV (partialV rhot) x v -
        (1 / 4 : ℝ) * rhot x v * (A_ρ x v * A_ρ x v - lam • (A_v x v * A_v x v)).trace +
        lam * calV x v) 0 ρ :=
    (hasDerivAt_const ρ (0 : ℝ)).congr_of_eventuallyEq hE3_ev
  have hE3_d' : HasDerivAt (fun x ↦
      partialRho rhot x v * partialRho twoSigma x v -
        lam * partialV rhot x v * partialV twoSigma x v +
        2 * lam * partialV (partialV rhot) x v -
        (1 / 4 : ℝ) * rhot x v * (A_ρ x v * A_ρ x v - lam • (A_v x v * A_v x v)).trace +
        lam * calV x v)
      (partialRho (partialRho rhot) ρ v * partialRho twoSigma ρ v +
          partialRho rhot ρ v * partialRho (partialRho twoSigma) ρ v -
        lam * (partialRho (partialV rhot) ρ v * partialV twoSigma ρ v +
          partialV rhot ρ v * partialRho (partialV twoSigma) ρ v) +
        2 * lam * partialRho (partialV (partialV rhot)) ρ v -
        (1 / 4 : ℝ) * partialRho rhot ρ v * (A_ρ ρ v * A_ρ ρ v - lam • (A_v ρ v * A_v ρ v)).trace -
        (1 / 2 : ℝ) * rhot ρ v *
          (A_ρ ρ v * matPartialRho A_ρ ρ v - lam • (A_v ρ v * matPartialRho A_v ρ v)).trace +
        lam * calV_ρ) ρ := by
    have htr_sub : HasDerivAt (fun x ↦ (A_ρ x v * A_ρ x v - lam • (A_v x v * A_v x v)).trace)
        (2 * (A_ρ ρ v * matPartialRho A_ρ ρ v -
          lam • (A_v ρ v * matPartialRho A_v ρ v)).trace) ρ := by
      have hd : HasDerivAt (fun x ↦ (A_ρ x v * A_ρ x v).trace -
          lam * (A_v x v * A_v x v).trace)
          ((entrywiseDeriv (fun x ↦ A_ρ x v) ρ * A_ρ ρ v +
              A_ρ ρ v * entrywiseDeriv (fun x ↦ A_ρ x v) ρ).trace -
            lam * (entrywiseDeriv (fun x ↦ A_v x v) ρ * A_v ρ v +
              A_v ρ v * entrywiseDeriv (fun x ↦ A_v x v) ρ).trace) ρ :=
        htr_Aρρ.sub (htr_Avρ.const_mul lam)
      refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ by
        simp [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul])).congr_deriv ?_
      simp only [Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
        matPartialRho_def]
      rw [Matrix.trace_mul_comm (entrywiseDeriv (fun x ↦ A_ρ x v) ρ) (A_ρ ρ v),
        Matrix.trace_mul_comm (entrywiseDeriv (fun x ↦ A_v x v) ρ) (A_v ρ v)]
      ring
    have hm1 := hd_rρ.1.mul hd_Sρ.1
    have hm2 := (hd_rv.1.const_mul lam).mul hd_Sv.1
    have hm3 := hd_rvv.const_mul (2 * lam)
    have hm4 := (hd_r.1.const_mul (1 / 4 : ℝ)).mul htr_sub
    have hm5 := hcalV_ρ.const_mul lam
    refine (((hm1.sub hm2).add hm3).sub hm4 |>.add hm5).congr_deriv ?_
    simp only [partialRho_def, partialV_def, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
    ring
  have hE3_ρ : partialRho (partialRho rhot) ρ v * partialRho twoSigma ρ v +
      partialRho rhot ρ v * partialRho (partialRho twoSigma) ρ v -
      lam * (partialRho (partialV rhot) ρ v * partialV twoSigma ρ v +
        partialV rhot ρ v * partialRho (partialV twoSigma) ρ v) +
      2 * lam * partialRho (partialV (partialV rhot)) ρ v -
      (1 / 4 : ℝ) * partialRho rhot ρ v * (A_ρ ρ v * A_ρ ρ v - lam • (A_v ρ v * A_v ρ v)).trace -
      (1 / 2 : ℝ) * rhot ρ v *
        (A_ρ ρ v * matPartialRho A_ρ ρ v - lam • (A_v ρ v * matPartialRho A_v ρ v)).trace +
      lam * calV_ρ = 0 := hE3_d'.unique hE3_d
  have hE5_d : HasDerivAt (fun y ↦
      partialRho rhot ρ y * partialV twoSigma ρ y +
        partialV rhot ρ y * partialRho twoSigma ρ y -
        2 * partialRho (partialV rhot) ρ y -
        (1 / 2 : ℝ) * rhot ρ y * (A_ρ ρ y * A_v ρ y).trace) 0 v :=
    (hasDerivAt_const v (0 : ℝ)).congr_of_eventuallyEq hE5_ev
  have hE5_d' : HasDerivAt (fun y ↦
      partialRho rhot ρ y * partialV twoSigma ρ y +
        partialV rhot ρ y * partialRho twoSigma ρ y -
        2 * partialRho (partialV rhot) ρ y -
        (1 / 2 : ℝ) * rhot ρ y * (A_ρ ρ y * A_v ρ y).trace)
      (partialV (partialRho rhot) ρ v * partialV twoSigma ρ v +
          partialRho rhot ρ v * partialV (partialV twoSigma) ρ v +
        partialV (partialV rhot) ρ v * partialRho twoSigma ρ v +
          partialV rhot ρ v * partialV (partialRho twoSigma) ρ v -
        2 * partialV (partialRho (partialV rhot)) ρ v -
        (1 / 2 : ℝ) * partialV rhot ρ v * (A_ρ ρ v * A_v ρ v).trace -
        (1 / 2 : ℝ) * rhot ρ v *
          (matPartialV A_ρ ρ v * A_v ρ v + A_ρ ρ v * matPartialV A_v ρ v).trace) v := by
    have hm1 := hd_rρ.2.mul hd_Sv.2
    have hm2 := hd_rv.2.mul hd_Sρ.2
    have hm3 := hd_rρv.const_mul 2
    have hm4 := (hd_r.2.const_mul (1 / 2 : ℝ)).mul htr_ρv_v
    refine (((hm1.add hm2).sub hm3).sub hm4).congr_deriv ?_
    simp only [partialRho_def, partialV_def, matPartialV_def]
    ring
  have hE5_v : partialV (partialRho rhot) ρ v * partialV twoSigma ρ v +
      partialRho rhot ρ v * partialV (partialV twoSigma) ρ v +
      partialV (partialV rhot) ρ v * partialRho twoSigma ρ v +
      partialV rhot ρ v * partialV (partialRho twoSigma) ρ v -
      2 * partialV (partialRho (partialV rhot)) ρ v -
      (1 / 2 : ℝ) * partialV rhot ρ v * (A_ρ ρ v * A_v ρ v).trace -
      (1 / 2 : ℝ) * rhot ρ v *
        (matPartialV A_ρ ρ v * A_v ρ v + A_ρ ρ v * matPartialV A_v ρ v).trace = 0 :=
    hE5_d'.unique hE5_d
  have hF : curvature2D (A_ρ ρ v) (A_v ρ v) (matPartialRho A_v ρ v) (matPartialV A_ρ ρ v) = 0 := by
    rw [matPartialRho_def, matPartialV_def]
    dsimp only [A_ρ, A_v]
    simp only [matPartialRho_def, matPartialV_def]
    exact curvature2D_maurerCartan_inv hM hunit
  have heq0 := heqs.self_of_nhds
  have hr0 := heq0.rhot_ne_zero
  have heqRhot := heq0.eqRhot
  have heqSigma := heq0.eqSigma
  have hcomb := congrArg₂ (· + lam * ·) hE3_ρ hE5_v
  simp only [mul_zero, add_zero, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul,
    smul_eq_mul] at heqSigma hcomb
  rw [hr_comm, hS_comm, hmc_eq_ρv.self_of_nhds,
    Matrix.trace_mul_comm (matPartialV A_ρ ρ v) (A_v ρ v),
    (trace_eq_of_curvature2D_zero hF).2,
    Matrix.trace_mul_comm (A_ρ ρ v) (matPartialRho A_ρ ρ v),
    Matrix.trace_mul_comm (A_ρ ρ v) (matPartialV A_v ρ v),
    Matrix.trace_mul_comm (A_ρ ρ v) (A_v ρ v)] at hcomb
  have hrsig : rhot ρ v * (lam * partialRho (partialRho twoSigma) ρ v +
      partialV (partialV twoSigma) ρ v) = -(1 / 4 : ℝ) * rhot ρ v *
      (lam * (A_ρ ρ v * A_ρ ρ v).trace + (A_v ρ v * A_v ρ v).trace) - calV ρ v := by
    rw [heqSigma]; field_simp [hr0]
  have htr := divCurrent2D_mul_trace (X := A_ρ ρ v) hr0 hdiv
  apply mul_left_cancel₀ hr0; field_simp [hr0]
  rcases sq_eq_one_iff.mp hlam with rfl | rfl
  · linear_combination -2 * rhot ρ v * hcomb + 2 * partialRho rhot ρ v * hrsig +
      2 * rhot ρ v * partialRho twoSigma ρ v * heqRhot + rhot ρ v * htr
  · linear_combination 2 * rhot ρ v * hcomb + 2 * partialRho rhot ρ v * hrsig +
      2 * rhot ρ v * partialRho twoSigma ρ v * heqRhot + rhot ρ v * htr

/-- `v`-solvability `(1687)` derived directly by differentiating the 2D flat field equations
for `C³` metric/dilaton fields `(rhot, twoSigma)` and `C²` coset matrix `M` (`A_μ = M⁻¹ ∂_μ M`)
and composing with `curvature2D_maurerCartan_inv`. -/
theorem solvability_v {ι : Type*} [Fintype ι] [DecidableEq ι] {lam : ℝ} (hlam : lam ^ 2 = 1)
    {rhot twoSigma calV : ℝ → ℝ → ℝ} {M : ℝ → ℝ → Matrix ι ι ℝ} {G : Matrix ι ι ℝ}
    {calV_v : ℝ} {ρ v : ℝ}
    (hrhot : ContDiffAt ℝ 3 (Function.uncurry rhot) (ρ, v))
    (hS : ContDiffAt ℝ 3 (Function.uncurry twoSigma) (ρ, v))
    (hM : ∀ i j, ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ M p.1 p.2 i j) (ρ, v))
    (hunit : IsUnit (M ρ v)) (hcalV_v : HasDerivAt (fun y ↦ calV ρ y) calV_v v)
    (heqs : let A_ρ := fun x y ↦ (M x y)⁻¹ * matPartialRho M x y
      let A_v := fun x y ↦ (M x y)⁻¹ * matPartialV M x y
      ∀ᶠ p : ℝ × ℝ in 𝓝 (ρ, v), FlatFieldEqs2D lam rhot twoSigma calV A_ρ A_v p.1 p.2)
    (hdiv : let A_ρ := fun x y ↦ (M x y)⁻¹ * matPartialRho M x y
      let A_v := fun x y ↦ (M x y)⁻¹ * matPartialV M x y
      divCurrent2D lam (rhot ρ v) (partialRho rhot ρ v) (partialV rhot ρ v)
        (A_ρ ρ v) (A_v ρ v) (matPartialRho A_ρ ρ v) (matPartialV A_v ρ v) = G) :
    (partialV rhot ρ v / rhot ρ v + partialV twoSigma ρ v) * calV ρ v =
      calV_v - (1 / 2 : ℝ) * rhot ρ v * (G * ((M ρ v)⁻¹ * matPartialV M ρ v)).trace := by
  dsimp only at heqs hdiv
  set A_ρ := fun x y ↦ (M x y)⁻¹ * matPartialRho M x y
  set A_v := fun x y ↦ (M x y)⁻¹ * matPartialV M x y
  have hr2 : ContDiffAt ℝ 2 (Function.uncurry rhot) (ρ, v) := hrhot.of_le (by norm_num)
  have hS2 : ContDiffAt ℝ 2 (Function.uncurry twoSigma) (ρ, v) := hS.of_le (by norm_num)
  have hr_ρ_cd : ContDiffAt ℝ 2 (Function.uncurry (partialRho rhot)) (ρ, v) :=
    contDiffAt_partialRho (n := 2) hrhot
  have hr_v_cd : ContDiffAt ℝ 2 (Function.uncurry (partialV rhot)) (ρ, v) :=
    contDiffAt_partialV (n := 2) hrhot
  have hS_ρ_cd : ContDiffAt ℝ 2 (Function.uncurry (partialRho twoSigma)) (ρ, v) :=
    contDiffAt_partialRho (n := 2) hS
  have hS_v_cd : ContDiffAt ℝ 2 (Function.uncurry (partialV twoSigma)) (ρ, v) :=
    contDiffAt_partialV (n := 2) hS
  have hr_ρρ_cd : ContDiffAt ℝ 1 (Function.uncurry (partialRho (partialRho rhot))) (ρ, v) :=
    contDiffAt_partialRho (n := 1) hr_ρ_cd
  have hr_vv_cd : ContDiffAt ℝ 1 (Function.uncurry (partialV (partialV rhot))) (ρ, v) :=
    contDiffAt_partialV (n := 1) hr_v_cd
  have hr_ρv_cd : ContDiffAt ℝ 1 (Function.uncurry (partialRho (partialV rhot))) (ρ, v) :=
    contDiffAt_partialRho (n := 1) hr_v_cd
  have hd_r := differentiableAt_partial_dirs (hr2.of_le (m := (1 : ℕ)) (by norm_num))
  have hd_rρ := differentiableAt_partial_dirs (hr_ρ_cd.of_le (m := (1 : ℕ)) (by norm_num))
  have hd_rv := differentiableAt_partial_dirs (hr_v_cd.of_le (m := (1 : ℕ)) (by norm_num))
  have hd_Sρ := differentiableAt_partial_dirs (hS_ρ_cd.of_le (m := (1 : ℕ)) (by norm_num))
  have hd_Sv := differentiableAt_partial_dirs (hS_v_cd.of_le (m := (1 : ℕ)) (by norm_num))
  have hd_rρρ := (differentiableAt_partial_dirs hr_ρρ_cd).2
  have hd_rvv := (differentiableAt_partial_dirs hr_vv_cd).2
  have hd_rρv := (differentiableAt_partial_dirs hr_ρv_cd).1
  have hS_comm : partialV (partialRho twoSigma) ρ v = partialRho (partialV twoSigma) ρ v :=
    partial_comm hS2
  have hr_comm1 : partialRho (partialRho (partialV rhot)) ρ v =
      partialRho (partialV (partialRho rhot)) ρ v := by
    have hr_v_ev : ∀ᶠ x in 𝓝 ρ,
        partialRho (partialV rhot) x v = partialV (partialRho rhot) x v := by
      have hr_ev : ∀ᶠ p in 𝓝 (ρ, v), ContDiffAt ℝ 2 (Function.uncurry rhot) p :=
        hr2.eventually (by simp)
      have ht : Filter.Tendsto (fun x : ℝ ↦ (x, v)) (𝓝 ρ) (𝓝 (ρ, v)) :=
        (continuousAt_id.prodMk continuousAt_const).tendsto
      exact (ht.eventually hr_ev).mono fun x hx ↦ (partial_comm hx).symm
    rw [partialRho_def, partialRho_def]
    exact Filter.EventuallyEq.deriv_eq hr_v_ev
  have hr_comm2 : partialRho (partialV (partialRho rhot)) ρ v =
      partialV (partialRho (partialRho rhot)) ρ v :=
    (partial_comm hr_ρ_cd).symm
  have hr_comm : partialRho (partialRho (partialV rhot)) ρ v =
      partialV (partialRho (partialRho rhot)) ρ v := hr_comm1.trans hr_comm2
  have hmc_eq : partialV (partialRho rhot) ρ v = partialRho (partialV rhot) ρ v :=
    partial_comm hr2
  obtain ⟨hAρρ, hAρv, hAvρ, hAvv⟩ := hasEntryDerivAt_maurerCartan_currents hM hunit
  have hAρρ' : ∀ i j, DifferentiableAt ℝ (fun x ↦ A_ρ x v i j) ρ := hAρρ
  have hAρv' : ∀ i j, DifferentiableAt ℝ (fun y ↦ A_ρ ρ y i j) v := hAρv
  have hAvρ' : ∀ i j, DifferentiableAt ℝ (fun x ↦ A_v x v i j) ρ := hAvρ
  have hAvv' : ∀ i j, DifferentiableAt ℝ (fun y ↦ A_v ρ y i j) v := hAvv
  have hE1_ev : ∀ᶠ y in 𝓝 v,
      lam * partialRho (partialRho rhot) ρ y + partialV (partialV rhot) ρ y = -calV ρ y :=
    (((continuous_const.prodMk continuous_id).continuousAt.tendsto).eventually heqs).mono
      fun _ h ↦ h.eqRhot
  have hE3_ev : ∀ᶠ y in 𝓝 v,
      partialRho rhot ρ y * partialRho twoSigma ρ y -
        lam * partialV rhot ρ y * partialV twoSigma ρ y +
        2 * lam * partialV (partialV rhot) ρ y -
        (1 / 4 : ℝ) * rhot ρ y * (A_ρ ρ y * A_ρ ρ y - lam • (A_v ρ y * A_v ρ y)).trace +
        lam * calV ρ y = 0 :=
    (((continuous_const.prodMk continuous_id).continuousAt.tendsto).eventually heqs).mono
      fun _ h ↦ h.eqRhoRho
  have hE5_ev : ∀ᶠ x in 𝓝 ρ,
      partialRho rhot x v * partialV twoSigma x v +
        partialV rhot x v * partialRho twoSigma x v -
        2 * partialRho (partialV rhot) x v -
        (1 / 2 : ℝ) * rhot x v * (A_ρ x v * A_v x v).trace = 0 :=
    (((continuous_id.prodMk continuous_const).continuousAt.tendsto).eventually heqs).mono
      fun _ h ↦ h.eqRhoV
  have heqRhot_v :
      lam * partialV (partialRho (partialRho rhot)) ρ v +
        partialV (partialV (partialV rhot)) ρ v = -calV_v := by
    have hd_lhs : HasDerivAt (fun y ↦ lam * partialRho (partialRho rhot) ρ y +
        partialV (partialV rhot) ρ y)
        (lam * partialV (partialRho (partialRho rhot)) ρ v +
          partialV (partialV (partialV rhot)) ρ v) v :=
      (hd_rρρ.const_mul lam).add hd_rvv
    have hd_rhs : HasDerivAt (fun y ↦ -calV ρ y) (-calV_v) v := hcalV_v.neg
    exact hd_lhs.unique (hd_rhs.congr_of_eventuallyEq hE1_ev)
  have htr_Aρv := hasDerivAt_trace_mul (hasEntryDerivAt_entrywiseDeriv hAρv')
    (hasEntryDerivAt_entrywiseDeriv hAρv')
  have htr_Avv := hasDerivAt_trace_mul (hasEntryDerivAt_entrywiseDeriv hAvv')
    (hasEntryDerivAt_entrywiseDeriv hAvv')
  have htr_ρv_ρ := hasDerivAt_trace_mul (hasEntryDerivAt_entrywiseDeriv hAρρ')
    (hasEntryDerivAt_entrywiseDeriv hAvρ')
  have hE3_d : HasDerivAt (fun y ↦
      partialRho rhot ρ y * partialRho twoSigma ρ y -
        lam * partialV rhot ρ y * partialV twoSigma ρ y +
        2 * lam * partialV (partialV rhot) ρ y -
        (1 / 4 : ℝ) * rhot ρ y * (A_ρ ρ y * A_ρ ρ y - lam • (A_v ρ y * A_v ρ y)).trace +
        lam * calV ρ y) 0 v :=
    (hasDerivAt_const v (0 : ℝ)).congr_of_eventuallyEq hE3_ev
  have hE3_d' : HasDerivAt (fun y ↦
      partialRho rhot ρ y * partialRho twoSigma ρ y -
        lam * partialV rhot ρ y * partialV twoSigma ρ y +
        2 * lam * partialV (partialV rhot) ρ y -
        (1 / 4 : ℝ) * rhot ρ y * (A_ρ ρ y * A_ρ ρ y - lam • (A_v ρ y * A_v ρ y)).trace +
        lam * calV ρ y)
      (partialV (partialRho rhot) ρ v * partialRho twoSigma ρ v +
          partialRho rhot ρ v * partialV (partialRho twoSigma) ρ v -
        lam * (partialV (partialV rhot) ρ v * partialV twoSigma ρ v +
          partialV rhot ρ v * partialV (partialV twoSigma) ρ v) +
        2 * lam * partialV (partialV (partialV rhot)) ρ v -
        (1 / 4 : ℝ) * partialV rhot ρ v * (A_ρ ρ v * A_ρ ρ v - lam • (A_v ρ v * A_v ρ v)).trace -
        (1 / 2 : ℝ) * rhot ρ v *
          (A_ρ ρ v * matPartialV A_ρ ρ v - lam • (A_v ρ v * matPartialV A_v ρ v)).trace +
        lam * calV_v) v := by
    have htr_sub : HasDerivAt (fun y ↦ (A_ρ ρ y * A_ρ ρ y - lam • (A_v ρ y * A_v ρ y)).trace)
        (2 * (A_ρ ρ v * matPartialV A_ρ ρ v -
          lam • (A_v ρ v * matPartialV A_v ρ v)).trace) v := by
      have hd : HasDerivAt (fun y ↦ (A_ρ ρ y * A_ρ ρ y).trace -
          lam * (A_v ρ y * A_v ρ y).trace)
          ((entrywiseDeriv (A_ρ ρ) v * A_ρ ρ v + A_ρ ρ v * entrywiseDeriv (A_ρ ρ) v).trace -
            lam * (entrywiseDeriv (A_v ρ) v * A_v ρ v +
              A_v ρ v * entrywiseDeriv (A_v ρ) v).trace) v :=
        htr_Aρv.sub (htr_Avv.const_mul lam)
      refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by
        simp [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul])).congr_deriv ?_
      simp only [Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
        matPartialV_def]
      rw [Matrix.trace_mul_comm (entrywiseDeriv (A_ρ ρ) v) (A_ρ ρ v),
        Matrix.trace_mul_comm (entrywiseDeriv (A_v ρ) v) (A_v ρ v)]
      ring
    have hm1 := hd_rρ.2.mul hd_Sρ.2
    have hm2 := (hd_rv.2.const_mul lam).mul hd_Sv.2
    have hm3 := hd_rvv.const_mul (2 * lam)
    have hm4 := (hd_r.2.const_mul (1 / 4 : ℝ)).mul htr_sub
    have hm5 := hcalV_v.const_mul lam
    refine (((hm1.sub hm2).add hm3).sub hm4 |>.add hm5).congr_deriv ?_
    simp only [partialRho_def, partialV_def, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
    ring
  have hE3_v : partialV (partialRho rhot) ρ v * partialRho twoSigma ρ v +
      partialRho rhot ρ v * partialV (partialRho twoSigma) ρ v -
      lam * (partialV (partialV rhot) ρ v * partialV twoSigma ρ v +
        partialV rhot ρ v * partialV (partialV twoSigma) ρ v) +
      2 * lam * partialV (partialV (partialV rhot)) ρ v -
      (1 / 4 : ℝ) * partialV rhot ρ v * (A_ρ ρ v * A_ρ ρ v - lam • (A_v ρ v * A_v ρ v)).trace -
      (1 / 2 : ℝ) * rhot ρ v *
        (A_ρ ρ v * matPartialV A_ρ ρ v - lam • (A_v ρ v * matPartialV A_v ρ v)).trace +
      lam * calV_v = 0 := hE3_d'.unique hE3_d
  have hE5_d : HasDerivAt (fun x ↦
      partialRho rhot x v * partialV twoSigma x v +
        partialV rhot x v * partialRho twoSigma x v -
        2 * partialRho (partialV rhot) x v -
        (1 / 2 : ℝ) * rhot x v * (A_ρ x v * A_v x v).trace) 0 ρ :=
    (hasDerivAt_const ρ (0 : ℝ)).congr_of_eventuallyEq hE5_ev
  have hE5_d' : HasDerivAt (fun x ↦
      partialRho rhot x v * partialV twoSigma x v +
        partialV rhot x v * partialRho twoSigma x v -
        2 * partialRho (partialV rhot) x v -
        (1 / 2 : ℝ) * rhot x v * (A_ρ x v * A_v x v).trace)
      (partialRho (partialRho rhot) ρ v * partialV twoSigma ρ v +
          partialRho rhot ρ v * partialRho (partialV twoSigma) ρ v +
        partialRho (partialV rhot) ρ v * partialRho twoSigma ρ v +
          partialV rhot ρ v * partialRho (partialRho twoSigma) ρ v -
        2 * partialRho (partialRho (partialV rhot)) ρ v -
        (1 / 2 : ℝ) * partialRho rhot ρ v * (A_ρ ρ v * A_v ρ v).trace -
        (1 / 2 : ℝ) * rhot ρ v *
          (matPartialRho A_ρ ρ v * A_v ρ v + A_ρ ρ v * matPartialRho A_v ρ v).trace) ρ := by
    have hm1 := hd_rρ.1.mul hd_Sv.1
    have hm2 := hd_rv.1.mul hd_Sρ.1
    have hm3 := hd_rρv.const_mul 2
    have hm4 := (hd_r.1.const_mul (1 / 2 : ℝ)).mul htr_ρv_ρ
    refine (((hm1.add hm2).sub hm3).sub hm4).congr_deriv ?_
    simp only [partialRho_def, partialV_def, matPartialRho_def]
    ring
  have hE5_ρ : partialRho (partialRho rhot) ρ v * partialV twoSigma ρ v +
      partialRho rhot ρ v * partialRho (partialV twoSigma) ρ v +
      partialRho (partialV rhot) ρ v * partialRho twoSigma ρ v +
      partialV rhot ρ v * partialRho (partialRho twoSigma) ρ v -
      2 * partialRho (partialRho (partialV rhot)) ρ v -
      (1 / 2 : ℝ) * partialRho rhot ρ v * (A_ρ ρ v * A_v ρ v).trace -
      (1 / 2 : ℝ) * rhot ρ v *
        (matPartialRho A_ρ ρ v * A_v ρ v + A_ρ ρ v * matPartialRho A_v ρ v).trace = 0 :=
    hE5_d'.unique hE5_d
  have hF : curvature2D (A_ρ ρ v) (A_v ρ v) (matPartialRho A_v ρ v) (matPartialV A_ρ ρ v) = 0 := by
    rw [matPartialRho_def, matPartialV_def]
    dsimp only [A_ρ, A_v]
    simp only [matPartialRho_def, matPartialV_def]
    exact curvature2D_maurerCartan_inv hM hunit
  have heq0 := heqs.self_of_nhds
  have hr0 := heq0.rhot_ne_zero
  have heqRhot := heq0.eqRhot
  have heqSigma := heq0.eqSigma
  have hcomb := congrArg₂ (· - ·) hE3_v hE5_ρ
  simp only [sub_zero, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul,
    smul_eq_mul] at heqSigma hcomb
  rw [hr_comm, hS_comm, hmc_eq,
    (trace_eq_of_curvature2D_zero hF).1, Matrix.trace_mul_comm (A_v ρ v) (matPartialV A_v ρ v)]
    at hcomb
  have hrsig : rhot ρ v * (lam * partialRho (partialRho twoSigma) ρ v +
      partialV (partialV twoSigma) ρ v) = -(1 / 4 : ℝ) * rhot ρ v *
      (lam * (A_ρ ρ v * A_ρ ρ v).trace + (A_v ρ v * A_v ρ v).trace) - calV ρ v := by
    rw [heqSigma]; field_simp [hr0]
  have htr := divCurrent2D_mul_trace (X := A_v ρ v) hr0 hdiv
  apply mul_left_cancel₀ hr0; field_simp [hr0]
  rcases sq_eq_one_iff.mp hlam with rfl | rfl
  · linear_combination 2 * rhot ρ v * hcomb + 2 * partialV rhot ρ v * hrsig +
      2 * rhot ρ v * partialV twoSigma ρ v * heqRhot - 4 * rhot ρ v * heqRhot_v + rhot ρ v * htr
  · linear_combination -2 * rhot ρ v * hcomb + 2 * partialV rhot ρ v * hrsig +
      2 * rhot ρ v * partialV twoSigma ρ v * heqRhot - 4 * rhot ρ v * heqRhot_v + rhot ρ v * htr

/-- Potential identity `∂_μ calV - ∑ I, ∂_I calV ∂_μ Φ^I = ∂_μ(log rhot + 2Σ) calV`. -/
theorem potential2D_deriv_sub_sum {κ : Type*} [Fintype κ] [DecidableEq κ]
    {rhot twoSigma : ℝ → ℝ} {Φ : ℝ → (κ → ℝ)} {W : (κ → ℝ) → ℝ} {W' : (κ → ℝ) →L[ℝ] ℝ}
    {x rhot' twoSigma' : ℝ} {Φ' : κ → ℝ} (hr : HasDerivAt rhot rhot' x) (hr0 : rhot x ≠ 0)
    (hs : HasDerivAt twoSigma twoSigma' x) (hΦ : ∀ I, HasDerivAt (fun y ↦ Φ y I) (Φ' I) x)
    (hW : HasFDerivAt W W' (Φ x)) :
    let calV := fun y ↦ potential2D (rhot y) (twoSigma y) (W (Φ y))
    HasDerivAt calV ((rhot' / rhot x + twoSigma') * calV x +
      ∑ I, potential2D (rhot x) (twoSigma x) (W' (Pi.single I 1)) * Φ' I) x ∧
    deriv calV x - ∑ I, potential2D (rhot x) (twoSigma x) (W' (Pi.single I 1)) * Φ' I =
      deriv (fun y ↦ Real.log (rhot y) + twoSigma y) x * calV x := by
  intro calV
  have hW'_sum : W' Φ' = ∑ I, W' (Pi.single I 1) * Φ' I := by
    conv_lhs => rw [show Φ' = ∑ I, Φ' I • Pi.single I (1 : ℝ) by
      ext J; simp [Pi.single_apply, mul_ite]]
    simp only [map_sum, map_smul, smul_eq_mul]; exact Finset.sum_congr rfl fun I _ ↦ mul_comm _ _
  have hd : HasDerivAt calV ((rhot' / rhot x + twoSigma') * calV x +
      ∑ I, potential2D (rhot x) (twoSigma x) (W' (Pi.single I 1)) * Φ' I) x := by
    dsimp only [calV]; simp_rw [potential2D_def]
    refine ((hr.fun_mul hs.exp).fun_mul
      (hW.comp_hasDerivAt x (hasDerivAt_pi.mpr hΦ))).congr_deriv
      (by rw [hW'_sum, Finset.mul_sum]; simp only [Function.comp_apply]; field_simp [hr0])
  exact ⟨hd, by rw [hd.deriv, ((hr.log hr0).fun_add hs).deriv]; ring⟩

/-- End-to-end Appendix A solvability and automatic consistency `(1677)-(1709)`:
for `C³` fields `(rhot, twoSigma)`, `C²` coset matrix `M` (`A_μ = M⁻¹ ∂_μ M`), and scalar potential
`calV = rhot * exp(twoSigma) * W(Φ)` solving `FlatFieldEqs2D` and the Hodge-star EOM
`d(rhot ⋆ A) = dv ∧ dρ (rhot G)` with `rhot G = ∑ I L, Tinv L I ∂_I calV • D^L`, both the
`ρ`- and `v`-solvability equations hold and agree identically with `potential2D_deriv_sub_sum`. -/
theorem flatFieldEqs2D_solvability_and_consistency {κ ι : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι] {lam : ℝ} (hlam : lam ^ 2 = 1)
    {rhot twoSigma : ℝ → ℝ → ℝ} {M : ℝ → ℝ → Matrix ι ι ℝ} {Φ : ℝ → ℝ → (κ → ℝ)}
    {W : (κ → ℝ) → ℝ} {W' : (κ → ℝ) →L[ℝ] ℝ} (D : κ → Matrix ι ι ℝ) (f Tinv : Matrix κ κ ℝ)
    {ρ v : ℝ}
    (hrhot : ContDiffAt ℝ 3 (Function.uncurry rhot) (ρ, v))
    (hS : ContDiffAt ℝ 3 (Function.uncurry twoSigma) (ρ, v))
    (hM : ∀ i j, ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ M p.1 p.2 i j) (ρ, v))
    (hunit : IsUnit (M ρ v))
    (hΦ_ρ : ∀ I, HasDerivAt (fun x ↦ Φ x v I) (partialRho (fun x y ↦ Φ x y I) ρ v) ρ)
    (hΦ_v : ∀ I, HasDerivAt (fun y ↦ Φ ρ y I) (partialV (fun x y ↦ Φ x y I) ρ v) v)
    (hW : HasFDerivAt W W' (Φ ρ v))
    (hT : Tinv * (f * Matrix.of fun K L ↦ (1 / 2 : ℝ) * (D K * D L).trace) = 1)
    (hAρ_decomp : (M ρ v)⁻¹ * matPartialRho M ρ v =
      ∑ I, ∑ J, (partialRho (fun x y ↦ Φ x y I) ρ v * f I J) • D J)
    (hAv_decomp : (M ρ v)⁻¹ * matPartialV M ρ v =
      ∑ I, ∑ J, (partialV (fun x y ↦ Φ x y I) ρ v * f I J) • D J)
    (heqs : let A_ρ := fun x y ↦ (M x y)⁻¹ * matPartialRho M x y
      let A_v := fun x y ↦ (M x y)⁻¹ * matPartialV M x y
      let calV := fun x y ↦ potential2D (rhot x y) (twoSigma x y) (W (Φ x y))
      ∀ᶠ p : ℝ × ℝ in 𝓝 (ρ, v), FlatFieldEqs2D lam rhot twoSigma calV A_ρ A_v p.1 p.2)
    (hHodge : let A_ρ := fun x y ↦ (M x y)⁻¹ * matPartialRho M x y
      let A_v := fun x y ↦ (M x y)⁻¹ * matPartialV M x y
      let dV := fun I ↦ potential2D (rhot ρ v) (twoSigma ρ v) (W' (Pi.single I 1))
      let rhotG := ∑ I, ∑ L, (Tinv L I * dV I) • D L
      let ω := fun x y ↦ rhot x y • hodgeStar2D lam (A_ρ x y, A_v x y)
      entrywiseDeriv (fun y ↦ (ω ρ y).1) v - entrywiseDeriv (fun x ↦ (ω x v).2) ρ = rhotG) :
    let A_ρ := (M ρ v)⁻¹ * matPartialRho M ρ v
    let A_v := (M ρ v)⁻¹ * matPartialV M ρ v
    let calV := fun x y ↦ potential2D (rhot x y) (twoSigma x y) (W (Φ x y))
    let dV := fun I ↦ potential2D (rhot ρ v) (twoSigma ρ v) (W' (Pi.single I 1))
    let G := (rhot ρ v)⁻¹ • ∑ I, ∑ L, (Tinv L I * dV I) • D L
    ((partialRho rhot ρ v / rhot ρ v + partialRho twoSigma ρ v) * calV ρ v =
        deriv (fun x ↦ calV x v) ρ - (1 / 2 : ℝ) * rhot ρ v * (G * A_ρ).trace ∧
      deriv (fun x ↦ calV x v) ρ - (1 / 2 : ℝ) * rhot ρ v * (G * A_ρ).trace =
        deriv (fun x ↦ calV x v) ρ - ∑ I, dV I * partialRho (fun x y ↦ Φ x y I) ρ v ∧
      deriv (fun x ↦ calV x v) ρ - ∑ I, dV I * partialRho (fun x y ↦ Φ x y I) ρ v =
        deriv (fun x ↦ Real.log (rhot x v) + twoSigma x v) ρ * calV ρ v) ∧
    ((partialV rhot ρ v / rhot ρ v + partialV twoSigma ρ v) * calV ρ v =
        deriv (fun y ↦ calV ρ y) v - (1 / 2 : ℝ) * rhot ρ v * (G * A_v).trace ∧
      deriv (fun y ↦ calV ρ y) v - (1 / 2 : ℝ) * rhot ρ v * (G * A_v).trace =
        deriv (fun y ↦ calV ρ y) v - ∑ I, dV I * partialV (fun x y ↦ Φ x y I) ρ v ∧
      deriv (fun y ↦ calV ρ y) v - ∑ I, dV I * partialV (fun x y ↦ Φ x y I) ρ v =
        deriv (fun y ↦ Real.log (rhot ρ y) + twoSigma ρ y) v * calV ρ v) := by
  dsimp only at heqs hHodge ⊢
  set A_ρ := fun x y ↦ (M x y)⁻¹ * matPartialRho M x y
  set A_v := fun x y ↦ (M x y)⁻¹ * matPartialV M x y
  set calV := fun x y ↦ potential2D (rhot x y) (twoSigma x y) (W (Φ x y))
  set dV := fun I ↦ potential2D (rhot ρ v) (twoSigma ρ v) (W' (Pi.single I 1))
  set rhotG := ∑ I, ∑ L, (Tinv L I * dV I) • D L
  set G := (rhot ρ v)⁻¹ • rhotG
  have hr0 := heqs.self_of_nhds.rhot_ne_zero
  have hr_d := differentiableAt_partial_dirs (hrhot.of_le (m := (1 : ℕ)) (by norm_num))
  have hS_d := differentiableAt_partial_dirs (hS.of_le (m := (1 : ℕ)) (by norm_num))
  obtain ⟨hAρρ, _, _, hAvv⟩ := hasEntryDerivAt_maurerCartan_currents hM hunit
  have hAρρ' : ∀ i j, DifferentiableAt ℝ (fun x ↦ A_ρ x v i j) ρ := hAρρ
  have hAvv' : ∀ i j, DifferentiableAt ℝ (fun y ↦ A_v ρ y i j) v := hAvv
  have hExt := extDeriv2D_hodgeStar2D_smul lam hr_d.1.differentiableAt hr_d.2.differentiableAt
    hAρρ' hAvv' hr0
  have hdiv_G : divCurrent2D lam (rhot ρ v) (partialRho rhot ρ v) (partialV rhot ρ v)
      (A_ρ ρ v) (A_v ρ v) (matPartialRho A_ρ ρ v) (matPartialV A_v ρ v) = G := by
    rw [partialRho_def, partialV_def, matPartialRho_def, matPartialV_def]
    have hsm : rhot ρ v • divCurrent2D lam (rhot ρ v) (deriv (fun x ↦ rhot x v) ρ)
        (deriv (rhot ρ) v) (A_ρ ρ v) (A_v ρ v)
        (entrywiseDeriv (fun x ↦ A_ρ x v) ρ) (entrywiseDeriv (A_v ρ) v) = rhotG :=
      hExt.symm.trans hHodge
    have hmul := congrArg ((rhot ρ v)⁻¹ • ·) hsm
    simpa [G, smul_smul, inv_mul_cancel₀ hr0] using hmul
  obtain ⟨hcalV_ρ, hpot_ρ⟩ := potential2D_deriv_sub_sum hr_d.1 hr0 hS_d.1 hΦ_ρ hW
  obtain ⟨hcalV_v, hpot_v⟩ := potential2D_deriv_sub_sum hr_d.2 hr0 hS_d.2 hΦ_v hW
  have hsolv_ρ := solvability_rho hlam hrhot hS hM hunit hcalV_ρ heqs hdiv_G
  have hsolv_v := solvability_v hlam hrhot hS hM hunit hcalV_v heqs hdiv_G
  have hcon_ρ := scalar_contraction_trace_eq D f Tinv (fun I ↦ partialRho (fun x y ↦ Φ x y I) ρ v)
    dV hT
  have hcon_v := scalar_contraction_trace_eq D f Tinv (fun I ↦ partialV (fun x y ↦ Φ x y I) ρ v)
    dV hT
  have htr_ρ : (1 / 2 : ℝ) * rhot ρ v * (G * A_ρ ρ v).trace =
      ∑ I, dV I * partialRho (fun x y ↦ Φ x y I) ρ v := by
    rw [show G * A_ρ ρ v = (rhot ρ v)⁻¹ • (rhotG * A_ρ ρ v) by simp [G], Matrix.trace_smul,
      smul_eq_mul, show (1 / 2 : ℝ) * rhot ρ v * ((rhot ρ v)⁻¹ * (rhotG * A_ρ ρ v).trace) =
        (rhot ρ v * (rhot ρ v)⁻¹) * ((1 / 2 : ℝ) * (rhotG * A_ρ ρ v).trace) by ring,
      mul_inv_cancel₀ hr0, one_mul]
    dsimp only [A_ρ]
    rw [hAρ_decomp]
    exact hcon_ρ
  have htr_v : (1 / 2 : ℝ) * rhot ρ v * (G * A_v ρ v).trace =
      ∑ I, dV I * partialV (fun x y ↦ Φ x y I) ρ v := by
    rw [show G * A_v ρ v = (rhot ρ v)⁻¹ • (rhotG * A_v ρ v) by simp [G], Matrix.trace_smul,
      smul_eq_mul, show (1 / 2 : ℝ) * rhot ρ v * ((rhot ρ v)⁻¹ * (rhotG * A_v ρ v).trace) =
        (rhot ρ v * (rhot ρ v)⁻¹) * ((1 / 2 : ℝ) * (rhotG * A_v ρ v).trace) by ring,
      mul_inv_cancel₀ hr0, one_mul]
    dsimp only [A_v]
    rw [hAv_decomp]
    exact hcon_v
  refine ⟨⟨?_, ?_, hpot_ρ⟩, ⟨?_, ?_, hpot_v⟩⟩
  · simpa [calV, hcalV_ρ.deriv] using hsolv_ρ
  · rw [htr_ρ]
  · simpa [calV, hcalV_v.deriv] using hsolv_v
  · rw [htr_v]

/-! ### 4. Appendix A: Scalar Variation `(1580)-(1619)` and Curved 2D EOMs `(1639)-(1650)` -/

section AppendixAVariations

/-- Target-space cyclic trace cancellation: for any symmetric inverse metric `ginv` and
variation generator `η`, `∑ μ ν, ginv μ ν * Tr([A μ, η] * A ν) = 0`. -/
theorem sum_metric_trace_adCommutator_eq_zero {ι : Type*} [Fintype ι]
    {ginv : Matrix (Fin 2) (Fin 2) ℝ} (hginv : ginv.IsSymm)
    (A : Fin 2 → Matrix ι ι ℝ) (η : Matrix ι ι ℝ) :
    ∑ μ : Fin 2, ∑ ν : Fin 2, ginv μ ν * (adCommutator (A μ) η * A ν).trace = 0 := by
  have hskew (μ ν : Fin 2) :
      (adCommutator (A μ) η * A ν).trace = -((adCommutator (A ν) η * A μ).trace) := by
    simp only [adCommutator_apply, Matrix.sub_mul, Matrix.trace_sub, Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm (A μ) (η * A ν), Matrix.trace_mul_comm (A ν) (η * A μ)]
    simp only [Matrix.mul_assoc]
    ring
  have h00 : (adCommutator (A 0) η * A 0).trace = 0 := by linarith [hskew 0 0]
  have h11 : (adCommutator (A 1) η * A 1).trace = 0 := by linarith [hskew 1 1]
  have hgs : ginv 0 1 = ginv 1 0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 0) hginv.eq
  simp only [Fin.sum_univ_two, h00, h11, hskew 0 1, hgs]
  ring

/-- Algebraic variation step `(1585) → (1598) → (1608) → (1612)+(1618)`: from the scalar
Euler–Lagrange equation `(1/2) Tr((M⁻¹ ∂M/∂Φ^I) M_div) = ∂_I calV` and Lie-algebra expansion
`M⁻¹ ∂M/∂Φ^I = ∑ J, f_{IJ} D^J`, `M_div = ∑ L, divCoeff L • D^L`, inverting `T = f * C` yields
`M_div = rhotG := ∑ I L, (Tinv L I * dV I) • D^L`. -/
theorem scalar_variation_eom_of_maurerCartan {κ ι : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype ι] (D : κ → Matrix ι ι ℝ) (f Tinv : Matrix κ κ ℝ) (divCoeff dV : κ → ℝ)
    (hT : Tinv * (f * Matrix.of fun K L ↦ (1 / 2 : ℝ) * (D K * D L).trace) = 1)
    (heom : let M_div := ∑ L, divCoeff L • D L
      ∀ I : κ, (1 / 2 : ℝ) * ((∑ J, f I J • D J) * M_div).trace = dV I) :
    (∀ L : κ, divCoeff L = ∑ I, Tinv L I * dV I) ∧
      (∑ L, divCoeff L • D L = ∑ I, ∑ L, (Tinv L I * dV I) • D L) := by
  let C : Matrix κ κ ℝ := Matrix.of fun K L ↦ (1 / 2 : ℝ) * (D K * D L).trace
  have heq : ∀ I : κ, ((f * C).mulVec divCoeff) I = dV I := fun I ↦ by
    have hI := heom I
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, C, Matrix.of_apply, Finset.sum_mul]
    simp only [Matrix.sum_mul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, Finset.mul_sum] at hI
    rw [← hI]
    exact Finset.sum_congr rfl fun L _ ↦ Finset.sum_congr rfl fun J _ ↦ by ring
  have hmul : (f * C).mulVec divCoeff = dV := funext heq
  have hdiv : divCoeff = Tinv.mulVec dV := by
    calc
      divCoeff = (1 : Matrix κ κ ℝ).mulVec divCoeff := (Matrix.one_mulVec divCoeff).symm
      _ = (Tinv * (f * C)).mulVec divCoeff := by rw [hT]
      _ = Tinv.mulVec ((f * C).mulVec divCoeff) := (Matrix.mulVec_mulVec divCoeff Tinv (f * C)).symm
      _ = Tinv.mulVec dV := by rw [hmul]
  have hL : ∀ L : κ, divCoeff L = ∑ I, Tinv L I * dV I := fun L ↦ by
    simpa [Matrix.mulVec, dotProduct] using congrFun hdiv L
  refine ⟨hL, ?_⟩
  simp_rw [hL]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun I _ ↦ by simp_rw [Finset.sum_smul]

/-- End-to-end Appendix A scalar Euler–Lagrange variation `(1580)-(1618)`: differentiating a
1-parameter variation `(s, ρ, v) ↦ M(s, ρ, v)` of the 2D scalar kinetic term
`-(1/4) rhot g^{μν} Tr(A_μ A_ν) - calV` via `variation_maurerCartan_inv`, cancelling the
commutator `[A_μ, η]` via `sum_metric_trace_adCommutator_eq_zero`, and applying
`scalar_variation_eom_of_maurerCartan` yields `M_div = rhotG`. -/
theorem scalar_action_variation_2d {κ ι : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι] {ginv : Matrix (Fin 2) (Fin 2) ℝ} (hginv : ginv.IsSymm)
    {M : ℝ → ℝ → ℝ → Matrix ι ι ℝ} {calV_var : ℝ → ℝ} {rhot : ℝ} {ρ v dcalV : ℝ}
    (hM_ρ : ∀ i j, ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ M p.1 p.2 v i j) (0, ρ))
    (hM_v : ∀ i j, ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ M p.1 ρ p.2 i j) (0, v))
    (hunit : IsUnit (M 0 ρ v)) (hcalV : HasDerivAt calV_var dcalV 0)
    (D : κ → Matrix ι ι ℝ) (f Tinv : Matrix κ κ ℝ) (divCoeff dV : κ → ℝ)
    (hT : Tinv * (f * Matrix.of fun K L ↦ (1 / 2 : ℝ) * (D K * D L).trace) = 1)
    (heom : let M_div := ∑ L, divCoeff L • D L
      ∀ I : κ, (1 / 2 : ℝ) * ((∑ J, f I J • D J) * M_div).trace = dV I) :
    let A : ℝ → Fin 2 → Matrix ι ι ℝ := fun s μ ↦ match μ with
      | 0 => (M s ρ v)⁻¹ * entrywiseDeriv (fun x ↦ M s x v) ρ
      | 1 => (M s ρ v)⁻¹ * entrywiseDeriv (fun y ↦ M s ρ y) v
    let η_ρ := fun x ↦ (M 0 x v)⁻¹ * entrywiseDeriv (fun s ↦ M s x v) 0
    let η_v := fun y ↦ (M 0 ρ y)⁻¹ * entrywiseDeriv (fun s ↦ M s ρ y) 0
    let dη : Fin 2 → Matrix ι ι ℝ := ![entrywiseDeriv η_ρ ρ, entrywiseDeriv η_v v]
    HasDerivAt (fun s ↦ -(1 / 4 : ℝ) * rhot *
        ∑ μ : Fin 2, ∑ ν : Fin 2, ginv μ ν * (A s μ * A s ν).trace - calV_var s)
      (-(1 / 2 : ℝ) * rhot * ∑ μ : Fin 2, ∑ ν : Fin 2,
        ginv μ ν * (dη μ * A 0 ν).trace - dcalV) 0 ∧
      (∀ L : κ, divCoeff L = ∑ I, Tinv L I * dV I) ∧
      (∑ L, divCoeff L • D L = ∑ I, ∑ L, (Tinv L I * dV I) • D L) := by
  intro A η_ρ η_v dη
  have hvar0 := variation_maurerCartan_inv (M := fun s x ↦ M s x v) hM_ρ hunit
  have hvar1 := variation_maurerCartan_inv (M := fun s y ↦ M s ρ y) hM_v hunit
  dsimp only at hvar0 hvar1
  obtain ⟨hl0, hr0, hds0, _⟩ := matrix_inv_data (M := fun s x ↦ M s x v) hM_ρ hunit
  obtain ⟨hl1, hr1, hds1, _⟩ := matrix_inv_data (M := fun s y ↦ M s ρ y) hM_v hunit
  have hM_cd0 : ∀ i j,
      ContDiffAt ℝ 1 (Function.uncurry fun s x ↦ entrywiseDeriv (fun y ↦ M s y v) x i j) (0, ρ) :=
    fun i j ↦ (contDiffAt_partialV (f := fun s x ↦ M s x v i j) (n := 1)
      (hM_ρ i j)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun p ↦ by
        simp [Function.uncurry, entrywiseDeriv_apply, partialV_def])
  have hM_cd1 : ∀ i j,
      ContDiffAt ℝ 1 (Function.uncurry fun s y ↦ entrywiseDeriv (fun z ↦ M s ρ z) y i j) (0, v) :=
    fun i j ↦ (contDiffAt_partialV (f := fun s y ↦ M s ρ y i j) (n := 1)
      (hM_v i j)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun p ↦ by
        simp [Function.uncurry, entrywiseDeriv_apply, partialV_def])
  have hd_M0 : ∀ i j, DifferentiableAt ℝ (fun s ↦ entrywiseDeriv (fun x ↦ M s x v) ρ i j) 0 :=
    fun i j ↦ (differentiableAt_partial_dirs (hM_cd0 i j)).1.differentiableAt
  have hd_M1 : ∀ i j, DifferentiableAt ℝ (fun s ↦ entrywiseDeriv (fun y ↦ M s ρ y) v i j) 0 :=
    fun i j ↦ (differentiableAt_partial_dirs (hM_cd1 i j)).1.differentiableAt
  have hdA0_diff : ∀ i j, DifferentiableAt ℝ (fun s ↦ A s 0 i j) 0 := fun i j ↦ by
    simp only [A, Matrix.mul_apply]
    exact DifferentiableAt.fun_sum fun k _ ↦ (hds0 i k).mul (hd_M0 k j)
  have hdA1_diff : ∀ i j, DifferentiableAt ℝ (fun s ↦ A s 1 i j) 0 := fun i j ↦ by
    simp only [A, Matrix.mul_apply]
    exact DifferentiableAt.fun_sum fun k _ ↦ (hds1 i k).mul (hd_M1 k j)
  have hdA : ∀ μ : Fin 2, HasEntryDerivAt (fun s ↦ A s μ)
      (dη μ + adCommutator (A 0 μ) (η_ρ ρ)) 0 := fun μ ↦ by
    fin_cases μ <;> dsimp
    · refine hasEntryDerivAt_iff.mpr fun i j ↦ ?_
      have hed : entrywiseDeriv (fun s ↦ A s 0) 0 = dη 0 + adCommutator (A 0 0) (η_ρ ρ) := hvar0
      rw [← hed]
      exact (hasEntryDerivAt_iff.mp (hasEntryDerivAt_entrywiseDeriv hdA0_diff)) i j
    · refine hasEntryDerivAt_iff.mpr fun i j ↦ ?_
      have hed : entrywiseDeriv (fun s ↦ A s 1) 0 = dη 1 + adCommutator (A 0 1) (η_ρ ρ) := hvar1
      rw [← hed]
      exact (hasEntryDerivAt_iff.mp (hasEntryDerivAt_entrywiseDeriv hdA1_diff)) i j
  have htr_d : ∀ μ ν : Fin 2, HasDerivAt (fun s ↦ ginv μ ν * (A s μ * A s ν).trace)
      (ginv μ ν * ((dη μ + adCommutator (A 0 μ) (η_ρ ρ)) * A 0 ν +
        A 0 μ * (dη ν + adCommutator (A 0 ν) (η_ρ ρ))).trace) 0 := fun μ ν ↦
    (hasDerivAt_trace_mul (hdA μ) (hdA ν)).const_mul (ginv μ ν)
  have hsum_d : HasDerivAt (fun s ↦ ∑ μ : Fin 2, ∑ ν : Fin 2,
        ginv μ ν * (A s μ * A s ν).trace)
      (∑ μ : Fin 2, ∑ ν : Fin 2, ginv μ ν *
        ((dη μ + adCommutator (A 0 μ) (η_ρ ρ)) * A 0 ν +
         A 0 μ * (dη ν + adCommutator (A 0 ν) (η_ρ ρ))).trace) 0 :=
    HasDerivAt.fun_sum fun μ _ ↦ HasDerivAt.fun_sum fun ν _ ↦ htr_d μ ν
  refine ⟨((hsum_d.const_mul (-(1 / 4 : ℝ) * rhot)).sub hcalV).congr_deriv ?_,
    scalar_variation_eom_of_maurerCartan D f Tinv divCoeff dV hT heom⟩
  · have hcomm_zero := sum_metric_trace_adCommutator_eq_zero hginv (A 0) (η_ρ ρ)
    have hgs : ginv 0 1 = ginv 1 0 :=
      congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 0) hginv.eq
    simp only [Matrix.add_mul, Matrix.trace_add, mul_add] at hcomm_zero ⊢
    simp only [Fin.sum_univ_two, hgs] at hcomm_zero ⊢
    rw [Matrix.trace_mul_comm (A 0 0) (dη 0), Matrix.trace_mul_comm (A 0 0) (dη 1),
      Matrix.trace_mul_comm (A 0 1) (dη 0), Matrix.trace_mul_comm (A 0 1) (dη 1)]
    rw [Matrix.trace_mul_comm (A 0 0) (adCommutator (A 0 0) (η_ρ ρ)),
      Matrix.trace_mul_comm (A 0 0) (adCommutator (A 0 1) (η_ρ ρ)),
      Matrix.trace_mul_comm (A 0 1) (adCommutator (A 0 0) (η_ρ ρ)),
      Matrix.trace_mul_comm (A 0 1) (adCommutator (A 0 1) (η_ρ ρ))]
    linear_combination (-(1 / 2 : ℝ) * rhot) * hcomm_zero

/-- Pointwise variation of `potential2D` with respect to `2Σ` and `rhot` for `(1639)` and
`(1642)`. -/
theorem hasDerivAt_potential2D (rhot twoSigma W : ℝ) :
    HasDerivAt (fun S ↦ potential2D rhot S W) (potential2D rhot twoSigma W) twoSigma ∧
      HasDerivAt (fun r ↦ potential2D r twoSigma W) (Real.exp twoSigma * W) rhot ∧
      (rhot ≠ 0 → HasDerivAt (fun r ↦ potential2D r twoSigma W)
        (potential2D rhot twoSigma W / rhot) rhot) := by
  refine ⟨?_, ?_, fun hr0 ↦ ?_⟩
  · have hS := ((Real.hasDerivAt_exp twoSigma).const_mul rhot).mul_const W
    exact (hS.congr_of_eventuallyEq (Filter.Eventually.of_forall fun S ↦
      potential2D_def rhot S W)).congr_deriv (potential2D_def rhot twoSigma W).symm
  · have hr := (hasDerivAt_id' rhot).mul_const (Real.exp twoSigma * W)
    refine (hr.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦ ?_)).congr_deriv ?_
    · rw [potential2D_def]; ring
    · ring
  · have hr := (hasDerivAt_id' rhot).mul_const (Real.exp twoSigma * W)
    refine (hr.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦ ?_)).congr_deriv ?_
    · rw [potential2D_def]; ring
    · rw [potential2D_def]; field_simp [hr0]

private lemma hasDerivAt_det_add_smul (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    HasDerivAt (fun t : ℝ ↦ (A + t • B).det) ((A.adjugate * B).trace) 0 := by
  have h1 := ((hasDerivAt_const (0 : ℝ) (A 0 0)).add ((hasDerivAt_id' (0 : ℝ)).mul_const (B 0 0)))
    |>.mul ((hasDerivAt_const (0 : ℝ) (A 1 1)).add ((hasDerivAt_id' (0 : ℝ)).mul_const (B 1 1)))
  have h2 := ((hasDerivAt_const (0 : ℝ) (A 0 1)).add ((hasDerivAt_id' (0 : ℝ)).mul_const (B 0 1)))
    |>.mul ((hasDerivAt_const (0 : ℝ) (A 1 0)).add ((hasDerivAt_id' (0 : ℝ)).mul_const (B 1 0)))
  refine ((h1.sub h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
  · simp [Matrix.det_fin_two]
  · simp [Matrix.trace_fin_two, Matrix.adjugate_fin_two, Matrix.vecMul, dotProduct,
      Fin.sum_univ_two]
    ring

private lemma hasDerivAt_sqrt_abs_inv_det {g ginv δginv : Matrix (Fin 2) (Fin 2) ℝ}
    (hinv : g * ginv = 1) (hg : g.IsSymm) :
    HasDerivAt (fun t : ℝ ↦ Real.sqrt |((ginv + t • δginv).det)⁻¹|)
      (-(1 / 2 : ℝ) * (∑ μ : Fin 2, ∑ ν : Fin 2, g μ ν * δginv μ ν) *
        Real.sqrt |(ginv.det)⁻¹|) 0 := by
  have hdet_mul : g.det * ginv.det = 1 := by rw [← Matrix.det_mul, hinv, Matrix.det_one]
  have hdet_ne : ginv.det ≠ 0 := right_ne_zero_of_mul_eq_one hdet_mul
  have hg_eq : g = (ginv.det)⁻¹ • ginv.adjugate := by
    have hmul : ginv * ((ginv.det)⁻¹ • ginv.adjugate) = 1 := by
      rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ hdet_ne, one_smul]
    calc
      g = g * 1 := (Matrix.mul_one g).symm
      _ = g * (ginv * ((ginv.det)⁻¹ • ginv.adjugate)) := by rw [hmul]
      _ = (g * ginv) * ((ginv.det)⁻¹ • ginv.adjugate) := (Matrix.mul_assoc _ _ _).symm
      _ = (ginv.det)⁻¹ • ginv.adjugate := by rw [hinv, Matrix.one_mul]
  have htr_adj : (ginv.adjugate * δginv).trace =
      ginv.det * ∑ μ : Fin 2, ∑ ν : Fin 2, g μ ν * δginv μ ν := by
    have hgT : g = gᵀ := hg.eq.symm
    have htr : (g * δginv).trace = ∑ μ : Fin 2, ∑ ν : Fin 2, g μ ν * δginv μ ν := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two]
      have h01 : g 1 0 = g 0 1 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 0) hgT
      rw [h01]; ring
    rw [← htr, hg_eq, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      ← mul_assoc, mul_inv_cancel₀ hdet_ne, one_mul]
  have hd_det := hasDerivAt_det_add_smul ginv δginv
  have hd_inv : HasDerivAt (fun t : ℝ ↦ ((ginv + t • δginv).det)⁻¹)
      (-((ginv.adjugate * δginv).trace) / (ginv.det) ^ 2) 0 :=
    (hd_det.inv (by simpa using hdet_ne)).congr_deriv (by simp)
  have hcont : ContinuousAt (fun t : ℝ ↦ (ginv + t • δginv).det) 0 := hd_det.continuousAt
  have hd_abs : HasDerivAt (fun t : ℝ ↦ |((ginv + t • δginv).det)⁻¹|)
      (-((ginv.adjugate * δginv).trace) / ginv.det * |(ginv.det)⁻¹|) 0 := by
    rcases lt_or_gt_of_ne hdet_ne with hneg | hpos
    · have hev : ∀ᶠ t in 𝓝 (0 : ℝ),
          |((ginv + t • δginv).det)⁻¹| = -((ginv + t • δginv).det)⁻¹ := by
        filter_upwards [hcont.eventually (gt_mem_nhds (by simpa using hneg))] with t ht
        exact abs_of_neg (inv_neg''.mpr ht)
      refine (hd_inv.neg.congr_of_eventuallyEq hev).congr_deriv ?_
      rw [abs_of_neg (inv_neg''.mpr hneg)]; ring
    · have hev : ∀ᶠ t in 𝓝 (0 : ℝ),
          |((ginv + t • δginv).det)⁻¹| = ((ginv + t • δginv).det)⁻¹ := by
        filter_upwards [hcont.eventually (lt_mem_nhds (by simpa using hpos))] with t ht
        exact abs_of_pos (inv_pos.mpr ht)
      refine (hd_inv.congr_of_eventuallyEq hev).congr_deriv ?_
      rw [abs_of_pos (inv_pos.mpr hpos)]; ring
  have hsqrt_ne : |(ginv.det)⁻¹| ≠ 0 := abs_ne_zero.mpr (inv_ne_zero hdet_ne)
  have hsqrt_pos : 0 < Real.sqrt |(ginv.det)⁻¹| :=
    Real.sqrt_pos.mpr (abs_pos.mpr (inv_ne_zero hdet_ne))
  refine (hd_abs.sqrt (by simpa using hsqrt_ne)).congr_deriv ?_
  rw [htr_adj, ← Real.mul_self_sqrt (abs_nonneg (ginv.det)⁻¹)]
  simp only [zero_smul, add_zero]
  rw [Real.sqrt_mul_self hsqrt_pos.le]
  field_simp [hdet_ne, hsqrt_pos.ne']

/-- Derivation of the curved 2D equations `(1639)-(1650)` from varying the 2D Lagrangian `(264)`:
if `rhot ≠ 0`, the `(2Σ, rhot)` Euler–Lagrange equations `(1639), (1642)` hold, `hessRhot.IsSymm`,
and the metric variation `δL₂ / δg^{μν}` vanishes against every symmetric inverse-metric
perturbation `δginv`, then all fields satisfy `CurvedFieldEqs2D`. -/
theorem curved_2d_metric_variation_eom {ι : Type*} [Fintype ι]
    {g ginv hessRhot hessS : Matrix (Fin 2) (Fin 2) ℝ} {rhot R₂ W twoSigma : ℝ}
    {dRhot dS : Fin 2 → ℝ} {A : Fin 2 → Matrix ι ι ℝ}
    (hr0 : rhot ≠ 0) (hinv : g * ginv = 1) (hg : g.IsSymm)
    (hhess : hessRhot.IsSymm)
    (hE_S : ∑ μ : Fin 2, ∑ ν : Fin 2, ginv μ ν * hessRhot μ ν =
      -(deriv (fun S ↦ potential2D rhot S W) twoSigma))
    (hE_r : ∑ μ : Fin 2, ∑ ν : Fin 2, ginv μ ν * hessS μ ν =
      R₂ - (1 / 4 : ℝ) * ∑ μ : Fin 2, ∑ ν : Fin 2, ginv μ ν * (A μ * A ν).trace -
        deriv (fun r ↦ potential2D r twoSigma W) rhot)
    (hmetric_var : ∀ δginv : Matrix (Fin 2) (Fin 2) ℝ, δginv.IsSymm →
      let L_mat : ℝ → ℝ := fun t ↦
        Real.sqrt |((ginv + t • δginv).det)⁻¹| *
          (∑ μ : Fin 2, ∑ ν : Fin 2, (ginv + t • δginv) μ ν * dRhot μ * dS ν -
           (1 / 4 : ℝ) * rhot * ∑ μ : Fin 2, ∑ ν : Fin 2,
             (ginv + t • δginv) μ ν * (A μ * A ν).trace -
           potential2D rhot twoSigma W)
      HasDerivAt L_mat
        (-(Real.sqrt |(ginv.det)⁻¹| * ∑ μ : Fin 2, ∑ ν : Fin 2, δginv μ ν *
            (g μ ν * (∑ σ : Fin 2, ∑ τ : Fin 2, ginv σ τ * hessRhot σ τ) - hessRhot μ ν))) 0) :
    CurvedFieldEqs2D g ginv rhot R₂ (potential2D rhot twoSigma W) dRhot dS hessRhot hessS A := by
  obtain ⟨hdS, hdr, _⟩ := hasDerivAt_potential2D rhot twoSigma W
  refine ⟨hr0, hinv, hg, ?_, ?_, fun μ ν ↦ ?_⟩
  · rwa [hdS.deriv] at hE_S
  · have hpr : deriv (fun r ↦ potential2D r twoSigma W) rhot =
        potential2D rhot twoSigma W / rhot := by
      rw [hdr.deriv, potential2D_def]; field_simp [hr0]
    rwa [hpr] at hE_r
  · have heq_sym : ∀ δginv : Matrix (Fin 2) (Fin 2) ℝ, δginv.IsSymm →
        ∑ a : Fin 2, ∑ b : Fin 2, δginv a b *
          (dRhot a * dS b + dRhot b * dS a -
            g a b * (∑ σ : Fin 2, ∑ τ : Fin 2, ginv σ τ * dRhot σ * dS τ) +
            2 * g a b * (∑ σ : Fin 2, ∑ τ : Fin 2, ginv σ τ * hessRhot σ τ) -
            2 * hessRhot a b -
            (1 / 2 : ℝ) * rhot * ((A a * A b).trace -
              (1 / 2 : ℝ) * g a b * (∑ σ : Fin 2, ∑ τ : Fin 2, ginv σ τ * (A σ * A τ).trace)) +
            g a b * potential2D rhot twoSigma W) = 0 := fun δginv hδ ↦ by
      have hdet_mul : g.det * ginv.det = 1 := by rw [← Matrix.det_mul, hinv, Matrix.det_one]
      have hdet_ne : ginv.det ≠ 0 := right_ne_zero_of_mul_eq_one hdet_mul
      have hsqrt_pos : 0 < Real.sqrt |(ginv.det)⁻¹| :=
        Real.sqrt_pos.mpr (abs_pos.mpr (inv_ne_zero hdet_ne))
      have hd_bulk : HasDerivAt (fun t : ℝ ↦
          ∑ a : Fin 2, ∑ b : Fin 2, (ginv + t • δginv) a b * dRhot a * dS b -
          (1 / 4 : ℝ) * rhot * ∑ a : Fin 2, ∑ b : Fin 2,
            (ginv + t • δginv) a b * (A a * A b).trace -
          potential2D rhot twoSigma W)
          (∑ a : Fin 2, ∑ b : Fin 2, δginv a b * dRhot a * dS b -
           (1 / 4 : ℝ) * rhot * ∑ a : Fin 2, ∑ b : Fin 2, δginv a b * (A a * A b).trace) 0 := by
        have ht1 : HasDerivAt (fun t : ℝ ↦
            ∑ a : Fin 2, ∑ b : Fin 2, (ginv + t • δginv) a b * dRhot a * dS b)
            (∑ a : Fin 2, ∑ b : Fin 2, δginv a b * dRhot a * dS b) 0 := by
          refine HasDerivAt.fun_sum fun a _ ↦ HasDerivAt.fun_sum fun b _ ↦ ?_
          have hlin := ((hasDerivAt_const (0 : ℝ) (ginv a b)).add
            ((hasDerivAt_id' (0 : ℝ)).mul_const (δginv a b))).mul_const (dRhot a * dS b)
          refine (hlin.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)).congr_deriv
            (by ring)
          simp [mul_assoc]
        have ht2 : HasDerivAt (fun t : ℝ ↦
            ∑ a : Fin 2, ∑ b : Fin 2, (ginv + t • δginv) a b * (A a * A b).trace)
            (∑ a : Fin 2, ∑ b : Fin 2, δginv a b * (A a * A b).trace) 0 := by
          refine HasDerivAt.fun_sum fun a _ ↦ HasDerivAt.fun_sum fun b _ ↦ ?_
          have hlin := ((hasDerivAt_const (0 : ℝ) (ginv a b)).add
            ((hasDerivAt_id' (0 : ℝ)).mul_const (δginv a b))).mul_const ((A a * A b).trace)
          refine (hlin.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)).congr_deriv
            (by ring)
          simp
        exact ((ht1.fun_sub (ht2.const_mul ((1 / 4 : ℝ) * rhot))).fun_sub
          (hasDerivAt_const (0 : ℝ) (potential2D rhot twoSigma W))).congr_deriv (sub_zero _)
      have hprod := (hasDerivAt_sqrt_abs_inv_det (δginv := δginv) hinv hg).fun_mul hd_bulk
      have hder := hprod.unique (hmetric_var δginv hδ)
      have hδ01 : δginv 1 0 = δginv 0 1 :=
        (congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 0) hδ.eq).symm
      simp only [zero_smul, add_zero] at hder
      exact mul_left_cancel₀ hsqrt_pos.ne' (show Real.sqrt |(ginv.det)⁻¹| *
          (∑ a : Fin 2, ∑ b : Fin 2, δginv a b *
            (dRhot a * dS b + dRhot b * dS a -
              g a b * (∑ σ : Fin 2, ∑ τ : Fin 2, ginv σ τ * dRhot σ * dS τ) +
              2 * g a b * (∑ σ : Fin 2, ∑ τ : Fin 2, ginv σ τ * hessRhot σ τ) -
              2 * hessRhot a b -
              (1 / 2 : ℝ) * rhot * ((A a * A b).trace -
                (1 / 2 : ℝ) * g a b * (∑ σ : Fin 2, ∑ τ : Fin 2, ginv σ τ * (A σ * A τ).trace)) +
              g a b * potential2D rhot twoSigma W)) = Real.sqrt |(ginv.det)⁻¹| * 0 by
        simp only [Fin.sum_univ_two, hδ01, mul_zero] at hder ⊢
        linear_combination 2 * hder)
    have hhess01 : hessRhot 1 0 = hessRhot 0 1 :=
      (congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 0) hhess.eq).symm
    have hg01 : g 1 0 = g 0 1 := (congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 0) hg.eq).symm
    have hsymm2 (a b d : ℝ) : (matrixTwo a b b d).IsSymm :=
      Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp
    fin_cases μ <;> fin_cases ν <;> dsimp
    · simpa [Fin.sum_univ_two] using heq_sym (matrixTwo 1 0 0 0) (hsymm2 1 0 0)
    · have h0 := heq_sym (matrixTwo 0 1 1 0) (hsymm2 0 1 0)
      simp only [Fin.sum_univ_two, matrixTwo_zero_zero, matrixTwo_zero_one, matrixTwo_one_zero,
        matrixTwo_one_one, zero_mul, zero_add, add_zero, one_mul, hhess01, hg01,
        Matrix.trace_mul_comm (A 1) (A 0)] at h0 ⊢
      linarith
    · have h0 := heq_sym (matrixTwo 0 1 1 0) (hsymm2 0 1 0)
      simp only [Fin.sum_univ_two, matrixTwo_zero_zero, matrixTwo_zero_one, matrixTwo_one_zero,
        matrixTwo_one_one, zero_mul, zero_add, add_zero, one_mul, hhess01, hg01,
        Matrix.trace_mul_comm (A 1) (A 0)] at h0 ⊢
      linarith
    · simpa [Fin.sum_univ_two] using heq_sym (matrixTwo 0 0 0 1) (hsymm2 0 0 1)

/-- Equivalence between `CurvedFieldEqs2D` specialized to the flat 2D metric
`g = diag(lam, 1)` (`lam ^ 2 = 1`, `R₂ = 0`, `Γ = 0`) and `FlatFieldEqs2D` on `C²` fields
`(rhot, twoSigma)`. -/
theorem curvedFieldEqs2D_flat_iff {ι : Type*} [Fintype ι] {lam : ℝ} (hlam : lam ^ 2 = 1)
    {rhot twoSigma calV : ℝ → ℝ → ℝ} {A_ρ A_v : ℝ → ℝ → Matrix ι ι ℝ} {ρ v : ℝ}
    (hrhot : ContDiffAt ℝ 2 (Function.uncurry rhot) (ρ, v)) :
    let g := matrixTwo lam 0 0 (1 : ℝ)
    let dRhot := ![partialRho rhot ρ v, partialV rhot ρ v]
    let dS := ![partialRho twoSigma ρ v, partialV twoSigma ρ v]
    let hessRhot := matrixTwo (partialRho (partialRho rhot) ρ v)
      (partialRho (partialV rhot) ρ v) (partialV (partialRho rhot) ρ v)
      (partialV (partialV rhot) ρ v)
    let hessS := matrixTwo (partialRho (partialRho twoSigma) ρ v)
      (partialRho (partialV twoSigma) ρ v) (partialV (partialRho twoSigma) ρ v)
      (partialV (partialV twoSigma) ρ v)
    let A := ![A_ρ ρ v, A_v ρ v]
    CurvedFieldEqs2D g g (rhot ρ v) 0 (calV ρ v) dRhot dS hessRhot hessS A ↔
      FlatFieldEqs2D lam rhot twoSigma calV A_ρ A_v ρ v := by
  intro g dRhot dS hessRhot hessS A
  have hg_inv : g * g = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [g, Matrix.mul_apply, Fin.sum_univ_two]
    simpa [← sq] using hlam
  have hg_symm : g.IsSymm := Matrix.ext fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [g]
  have hr_comm : partialV (partialRho rhot) ρ v = partialRho (partialV rhot) ρ v :=
    partial_comm hrhot
  have htr_box_r : ∑ μ : Fin 2, ∑ ν : Fin 2, g μ ν * hessRhot μ ν =
      lam * partialRho (partialRho rhot) ρ v + partialV (partialV rhot) ρ v := by
    simp [Fin.sum_univ_two, g, hessRhot]
  have htr_box_S : ∑ μ : Fin 2, ∑ ν : Fin 2, g μ ν * hessS μ ν =
      lam * partialRho (partialRho twoSigma) ρ v + partialV (partialV twoSigma) ρ v := by
    simp [Fin.sum_univ_two, g, hessS]
  have htr_AA : ∑ μ : Fin 2, ∑ ν : Fin 2, g μ ν * (A μ * A ν).trace =
      (lam • (A_ρ ρ v * A_ρ ρ v) + A_v ρ v * A_v ρ v).trace := by
    simp [Fin.sum_univ_two, g, A, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
  have hd_inner : ∑ σ : Fin 2, ∑ τ : Fin 2, g σ τ * dRhot σ * dS τ =
      lam * partialRho rhot ρ v * partialRho twoSigma ρ v +
        partialV rhot ρ v * partialV twoSigma ρ v := by
    simp [Fin.sum_univ_two, g, dRhot, dS]
  have heq00_iff :
      (dRhot 0 * dS 0 + dRhot 0 * dS 0 -
          g 0 0 * (∑ σ : Fin 2, ∑ τ : Fin 2, g σ τ * dRhot σ * dS τ) +
          2 * g 0 0 * (∑ σ : Fin 2, ∑ τ : Fin 2, g σ τ * hessRhot σ τ) -
          2 * hessRhot 0 0 - (1 / 2 : ℝ) * rhot ρ v * ((A 0 * A 0).trace -
            (1 / 2 : ℝ) * g 0 0 * (∑ σ : Fin 2, ∑ τ : Fin 2, g σ τ * (A σ * A τ).trace)) +
          g 0 0 * calV ρ v = 0) ↔
      (partialRho rhot ρ v * partialRho twoSigma ρ v -
          lam * partialV rhot ρ v * partialV twoSigma ρ v +
          2 * lam * partialV (partialV rhot) ρ v -
          (1 / 4 : ℝ) * rhot ρ v * (A_ρ ρ v * A_ρ ρ v - lam • (A_v ρ v * A_v ρ v)).trace +
          lam * calV ρ v = 0) := by
    rw [htr_box_r, htr_AA, hd_inner]
    simp only [dRhot, dS, g, hessRhot, A, Matrix.cons_val_zero, matrixTwo_zero_zero,
      Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
    rcases sq_eq_one_iff.mp hlam with rfl | rfl <;>
      constructor <;> intro h <;> linear_combination h
  have heq11_iff :
      (dRhot 1 * dS 1 + dRhot 1 * dS 1 -
          g 1 1 * (∑ σ : Fin 2, ∑ τ : Fin 2, g σ τ * dRhot σ * dS τ) +
          2 * g 1 1 * (∑ σ : Fin 2, ∑ τ : Fin 2, g σ τ * hessRhot σ τ) -
          2 * hessRhot 1 1 - (1 / 2 : ℝ) * rhot ρ v * ((A 1 * A 1).trace -
            (1 / 2 : ℝ) * g 1 1 * (∑ σ : Fin 2, ∑ τ : Fin 2, g σ τ * (A σ * A τ).trace)) +
          g 1 1 * calV ρ v = 0) ↔
      (partialV rhot ρ v * partialV twoSigma ρ v -
          lam * partialRho rhot ρ v * partialRho twoSigma ρ v +
          2 * lam * partialRho (partialRho rhot) ρ v -
          (1 / 4 : ℝ) * rhot ρ v * (A_v ρ v * A_v ρ v - lam • (A_ρ ρ v * A_ρ ρ v)).trace +
          calV ρ v = 0) := by
    rw [htr_box_r, htr_AA, hd_inner]
    simp only [dRhot, dS, g, hessRhot, A, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      matrixTwo_one_one, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
    constructor <;> intro h <;> linear_combination h
  have heq01_iff :
      (dRhot 0 * dS 1 + dRhot 1 * dS 0 -
          g 0 1 * (∑ σ : Fin 2, ∑ τ : Fin 2, g σ τ * dRhot σ * dS τ) +
          2 * g 0 1 * (∑ σ : Fin 2, ∑ τ : Fin 2, g σ τ * hessRhot σ τ) -
          2 * hessRhot 0 1 - (1 / 2 : ℝ) * rhot ρ v * ((A 0 * A 1).trace -
            (1 / 2 : ℝ) * g 0 1 * (∑ σ : Fin 2, ∑ τ : Fin 2, g σ τ * (A σ * A τ).trace)) +
          g 0 1 * calV ρ v = 0) ↔
      (partialRho rhot ρ v * partialV twoSigma ρ v +
          partialV rhot ρ v * partialRho twoSigma ρ v -
          2 * partialRho (partialV rhot) ρ v -
          (1 / 2 : ℝ) * rhot ρ v * (A_ρ ρ v * A_v ρ v).trace = 0) := by
    simp only [dRhot, dS, g, hessRhot, A, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, matrixTwo_zero_one, zero_mul, sub_zero, add_zero, mul_zero]
  have heq10_iff :
      (dRhot 1 * dS 0 + dRhot 0 * dS 1 -
          g 1 0 * (∑ σ : Fin 2, ∑ τ : Fin 2, g σ τ * dRhot σ * dS τ) +
          2 * g 1 0 * (∑ σ : Fin 2, ∑ τ : Fin 2, g σ τ * hessRhot σ τ) -
          2 * hessRhot 1 0 - (1 / 2 : ℝ) * rhot ρ v * ((A 1 * A 0).trace -
            (1 / 2 : ℝ) * g 1 0 * (∑ σ : Fin 2, ∑ τ : Fin 2, g σ τ * (A σ * A τ).trace)) +
          g 1 0 * calV ρ v = 0) ↔
      (partialRho rhot ρ v * partialV twoSigma ρ v +
          partialV rhot ρ v * partialRho twoSigma ρ v -
          2 * partialRho (partialV rhot) ρ v -
          (1 / 2 : ℝ) * rhot ρ v * (A_ρ ρ v * A_v ρ v).trace = 0) := by
    simp only [dRhot, dS, g, hessRhot, A, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, matrixTwo_one_zero, zero_mul, sub_zero, add_zero, mul_zero,
      hr_comm, Matrix.trace_mul_comm (A_v ρ v) (A_ρ ρ v)]
    constructor <;> intro h <;> linear_combination h
  constructor
  · intro hc
    refine ⟨hc.rhot_ne_zero, ?_, ?_, ?_, ?_, ?_⟩
    · have h1 := hc.eqRhot; rwa [htr_box_r] at h1
    · have h2 := hc.eqSigma
      rw [htr_box_S, htr_AA, zero_sub] at h2
      linear_combination h2
    · exact heq00_iff.mp (hc.eqMetric 0 0)
    · exact heq11_iff.mp (hc.eqMetric 1 1)
    · exact heq01_iff.mp (hc.eqMetric 0 1)
  · intro hf
    refine ⟨hf.rhot_ne_zero, hg_inv, hg_symm, ?_, ?_, fun μ ν ↦ ?_⟩
    · rw [htr_box_r]; exact hf.eqRhot
    · rw [htr_box_S, htr_AA, zero_sub]
      linear_combination hf.eqSigma
    · fin_cases μ <;> fin_cases ν
      · exact heq00_iff.mpr hf.eqRhoRho
      · exact heq01_iff.mpr hf.eqRhoV
      · exact heq10_iff.mpr hf.eqRhoV
      · exact heq11_iff.mpr hf.eqVV

end AppendixAVariations

end Papers.arxiv_2404_18247
