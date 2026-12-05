module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yong Luo, Xianjing Zheng, "Universal
   inequalities for eigenvalues of the Dirichlet Laplacian on conformally flat Riemannian
   manifolds", arXiv:2412.15643, https://arxiv.org/abs/2412.15643. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_15643.ConformalCalculus

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace

/-!
# General Universal Inequality on Conformally Flat Manifolds (Proposition 1.1)

Formalization of Section 3 and Proposition 1.1 (`\label{theorem 1}` / `\label{the first result}`) of
Luo and Zheng (`arXiv:2412.15643`):

For an `n`-dimensional conformally flat domain `(U, g̃)` with `g̃ = e^(2f) g` and a bounded
smooth domain `Ω ⊆ U` with Dirichlet Laplacian eigenvalues `λ₀ ≤ λ₁ ≤ … ≤ λ_k` and
`L²(Ω, dV_{g̃})`-orthonormal eigenfunctions `u₀, …, u_{k-1}`, each coordinate `x_p` (`p : Fin n`)
satisfies
```
  ∑ i, (λ_k - λ_i)^2 * ∫ x in Ω, x_p u_i (-2 ⟪∇̃ x_p, ∇̃ u_i⟫ - (n - 2) e^(-2f) ⟪∇ f, ∇ x_p⟫ u_i)
    ≤ ∑ i, (λ_k - λ_i) * ∫ x in Ω, (2 ⟪∇̃ x_p, ∇̃ u_i⟫ + (n - 2) e^(-2f) ⟪∇ f, ∇ x_p⟫ u_i)^2.
```

The proof follows Section 3 step by step:
1. Trial functions `φ_i = x_p u_i - ∑_j a_{ij} u_j` with `a_{ij} = ∫_Ω x_p u_i u_j dV_{g̃}` are
   orthogonal to `u₀, …, u_{k-1}` and vanish on `∂Ω`.
2. Green's identities on `Ω` give
   `∫_Ω φ_i (-Δ̃ φ_i) = λ_i ‖φ_i‖² - ∫_Ω φ_i (Δ̃ x_p u_i + 2 ⟪∇̃ x_p, ∇̃ u_i⟫)` (`(3.1)`) and
   `(λ_k - λ_i) ‖φ_i‖² ≤ ∫_Ω x_p u_i q_i + ∑_j (λ_i - λ_j) a_{ij}²` (`(3.3)`).
3. The skew-symmetric matrix `r_{ij} = (λ_i - λ_j) a_{ij}` and Cauchy–Schwarz yield a completed
   sum of squares `∑_{i,j} (λ_k - λ_i) ((λ_j - λ_i) a_{ij} + r_{ij})² ≥ 0`, establishing `(1.6)`.

## Main declarations

* `coordGradTerm`, `laplaceBeltrami_coordFun`
* `green_identity_on_domain`, `green_symm_on_domain`
* `proposition_1_1`, `proposition_1_1_sum`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2412.15643`):
* Section 1, Proposition 1.1 (`\label{theorem 1}`, Equation `(1.6)` `\label{the first result}`).
* Section 3, Equations `(3.1)`, `(3.2)`,
  `(3.3)`, `(3.4)`, `(3.5)`–`(3.8)`.

## Formalization Notes

None.
-/

public section

open Bundle MeasureTheory Set TauCeti TopologicalSpace
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace Papers.arxiv_2412_15643

/-! ### Coordinate Laplacian and Green's Identities on `Ω` -/

section CoordinateLaplacian

variable {n : ℕ} {U : Opens (Eucl n)} {f : U → ℝ}
  (hf : ContMDiff 𝓘(ℝ, Eucl n) 𝓘(ℝ) ∞ f)

/-- The scalar combination `2 ⟪∇̃ x_p, ∇̃ v⟫_{g̃} + (n - 2) e^(-2f) ⟪∇ f, ∇ x_p⟫_g v` appearing
in Proposition 1.1. -/
@[expose] def coordGradTerm (p : Fin n) (v : ConformalOpen hf → ℝ)
    (x : ConformalOpen hf) : ℝ :=
  2 * inner ℝ
      (TauCeti.Manifold.mgradient 𝓘(ℝ, Eucl n) (coordFun hf p) x)
      (TauCeti.Manifold.mgradient 𝓘(ℝ, Eucl n) v x) +
    ((n : ℝ) - 2) * Real.exp (-2 * f x.ofWithMetric) *
      (let _ : RiemannianBundle (fun z : U ↦ TangentSpace 𝓘(ℝ, Eucl n) z) :=
          ⟨(flatMetricOpen U).toRiemannianMetric⟩;
        inner ℝ (TauCeti.Manifold.mgradient 𝓘(ℝ, Eucl n) f x.ofWithMetric)
          (TauCeti.Manifold.mgradient 𝓘(ℝ, Eucl n) (fun z : U ↦ z.1 p) x.ofWithMetric)) *
      v x

@[simp] theorem coordGradTerm_apply (p : Fin n) (v : ConformalOpen hf → ℝ)
    (x : ConformalOpen hf) :
    coordGradTerm hf p v x =
      2 * inner ℝ
          (TauCeti.Manifold.mgradient 𝓘(ℝ, Eucl n) (coordFun hf p) x)
          (TauCeti.Manifold.mgradient 𝓘(ℝ, Eucl n) v x) +
        ((n : ℝ) - 2) * Real.exp (-2 * f x.ofWithMetric) *
          (let _ : RiemannianBundle (fun z : U ↦ TangentSpace 𝓘(ℝ, Eucl n) z) :=
              ⟨(flatMetricOpen U).toRiemannianMetric⟩;
            inner ℝ (TauCeti.Manifold.mgradient 𝓘(ℝ, Eucl n) f x.ofWithMetric)
              (TauCeti.Manifold.mgradient 𝓘(ℝ, Eucl n) (fun z : U ↦ z.1 p) x.ofWithMetric)) *
          v x := rfl

/-- **Conformal Laplacian of the coordinate function `x_p`** (`arXiv:2412.15643`, Section 3):
since `Δ_g x_p = 0`, `Δ̃ x_p = (n - 2) e^(-2f) ⟪∇ f, ∇ x_p⟫_g`. -/
theorem laplaceBeltrami_coordFun (p : Fin n) (x : ConformalOpen hf) :
    TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, Eucl n) (coordFun hf p) x =
      ((n : ℝ) - 2) * Real.exp (-2 * f x.ofWithMetric) *
        (let _ : RiemannianBundle (fun z : U ↦ TangentSpace 𝓘(ℝ, Eucl n) z) :=
            ⟨(flatMetricOpen U).toRiemannianMetric⟩;
          inner ℝ (TauCeti.Manifold.mgradient 𝓘(ℝ, Eucl n) f x.ofWithMetric)
            (TauCeti.Manifold.mgradient 𝓘(ℝ, Eucl n) (fun z : U ↦ z.1 p) x.ofWithMetric)) := by
  let y : U := x.ofWithMetric
  have hproj_contDiff :
      ContDiff ℝ ∞ (fun z : Eucl n ↦ (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) p) z) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) p).contDiff
  have hcoord_eq :
      coordFun hf p = (fun z : U ↦ (z.1 p : ℝ)) ∘ TauCeti.WithMetric.ofWithMetric := rfl
  have hiso :
      (let _ : RiemannianBundle (fun z : U ↦ TangentSpace 𝓘(ℝ, Eucl n) z) :=
          ⟨(conformalMetricOpen hf).toRiemannianMetric⟩;
        TauCeti.IsLocalRiemannianIsometry 𝓘(ℝ, Eucl n) 𝓘(ℝ, Eucl n)
          (TauCeti.WithMetric.ofWithMetric : ConformalOpen hf → U)) := by
    let _ : RiemannianBundle (fun z : U ↦ TangentSpace 𝓘(ℝ, Eucl n) z) :=
      ⟨(conformalMetricOpen hf).toRiemannianMetric⟩
    refine ⟨TauCeti.WithMetric.contMDiff_ofWithMetric, fun z ↦ ?_, fun z v w ↦ ?_⟩
    · rw [TauCeti.WithMetric.mfderiv_ofWithMetric]
      exact ⟨ContinuousLinearEquiv.refl ℝ (TangentSpace 𝓘(ℝ, Eucl n) z), rfl⟩
    · simp only [TauCeti.WithMetric.inner_def, TauCeti.WithMetric.mfderiv_ofWithMetric_apply]
      rfl
  have hlap_pull :
      TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, Eucl n) (coordFun hf p) x =
      (let _ : RiemannianBundle (fun z : U ↦ TangentSpace 𝓘(ℝ, Eucl n) z) :=
          ⟨(conformalMetricOpen hf).toRiemannianMetric⟩;
        TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, Eucl n) (fun z : U ↦ (z.1 p : ℝ)) y) := by
    let _ : RiemannianBundle (fun z : U ↦ TangentSpace 𝓘(ℝ, Eucl n) z) :=
      ⟨(conformalMetricOpen hf).toRiemannianMetric⟩
    rw [hcoord_eq]
    exact hiso.laplaceBeltrami_comp (x := x)
      (((hproj_contDiff.contMDiff.comp contMDiff_subtype_val).of_le (by norm_num)).contMDiffAt)
  have hproj_u : ContMDiffAt 𝓘(ℝ, Eucl n) 𝓘(ℝ) 2 (fun z : U ↦ (z.1 p : ℝ)) y :=
    ((hproj_contDiff.contMDiff.comp contMDiff_subtype_val).of_le (by norm_num)).contMDiffAt
  rw [hlap_pull, laplaceBeltrami_conformal hf hproj_u]
  have hflat_lap :
      (let _ : RiemannianBundle (fun z : U ↦ TangentSpace 𝓘(ℝ, Eucl n) z) :=
          ⟨(flatMetricOpen U).toRiemannianMetric⟩;
        TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, Eucl n) (fun z : U ↦ (z.1 p : ℝ)) y) = 0 := by
    change (let _ : RiemannianBundle (fun z : U ↦ TangentSpace 𝓘(ℝ, Eucl n) z) :=
          ⟨(flatMetricOpen U).toRiemannianMetric⟩;
        TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, Eucl n)
          ((fun z : Eucl n ↦ (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) p) z) ∘ Subtype.val) y) = 0
    rw [laplaceBeltrami_flat_comp_val U (hproj_contDiff.of_le (by simp)) y]
    have hlin : (fun z : Eucl n ↦ (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) p) z) =
        ⇑(EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) p) := rfl
    rw [hlin, InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
      (stdOrthonormalBasis ℝ (Eucl n))]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hf1 : fderiv ℝ (fun x : Eucl n ↦ x.ofLp p) =
        fun _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) p).toContinuousLinearMap :=
      funext fun z ↦
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) p).toContinuousLinearMap.hasFDerivAt.fderiv
    simp [iteratedFDeriv_two_apply, hf1]
  dsimp only
  rw [hflat_lap, zero_add]
  ring

lemma coordGradTerm_eq_laplaceBeltrami_add (p : Fin n) (v : ConformalOpen hf → ℝ)
    (x : ConformalOpen hf) :
    coordGradTerm hf p v x =
      2 * inner ℝ
          (TauCeti.Manifold.mgradient 𝓘(ℝ, Eucl n) (coordFun hf p) x)
          (TauCeti.Manifold.mgradient 𝓘(ℝ, Eucl n) v x) +
        TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, Eucl n) (coordFun hf p) x * v x := by
  rw [coordGradTerm, laplaceBeltrami_coordFun]

end CoordinateLaplacian

/-! ### Green's Identities on Bounded Smooth Domains -/

section DomainGreen

variable {n : ℕ} {U : Opens (Eucl n)} {f : U → ℝ}
  {hf : ContMDiff 𝓘(ℝ, Eucl n) 𝓘(ℝ) ∞ f}

/-- **Green's first identity on `Ω`** derived from the divergence theorem on `Ω`:
for `C²` functions `v, w` with `v = 0` on `∂Ω`,
`∫_Ω v (-Δ̃ w) dV_{g̃} = ∫_Ω ⟪∇̃ v, ∇̃ w⟫_{g̃} dV_{g̃}`. -/
theorem green_identity_on_domain (Ω : Opens (ConformalOpen hf))
    (hdiv : ∀ (v : ConformalOpen hf → ℝ)
        (X : (x : ConformalOpen hf) → TangentSpace 𝓘(ℝ, Eucl n) x),
      ContMDiff 𝓘(ℝ, Eucl n) 𝓘(ℝ) 1 v →
      Set.EqOn v 0 (frontier (Ω : Set (ConformalOpen hf))) →
      ContMDiff 𝓘(ℝ, Eucl n) (𝓘(ℝ, Eucl n)).tangent 1
        (fun x ↦ (⟨x, X x⟩ : TangentBundle 𝓘(ℝ, Eucl n) (ConformalOpen hf))) →
      ∫ x in (Ω : Set (ConformalOpen hf)),
          v x * TauCeti.Manifold.divergence 𝓘(ℝ, Eucl n) X x
          ∂TauCeti.riemannianVolume 𝓘(ℝ, Eucl n) (ConformalOpen hf) =
        -∫ x in (Ω : Set (ConformalOpen hf)), mvfderiv 𝓘(ℝ, Eucl n) v x (X x)
          ∂TauCeti.riemannianVolume 𝓘(ℝ, Eucl n) (ConformalOpen hf))
    {v w : ConformalOpen hf → ℝ}
    (hv : ContMDiff 𝓘(ℝ, Eucl n) 𝓘(ℝ) 2 v)
    (hw : ContMDiff 𝓘(ℝ, Eucl n) 𝓘(ℝ) 2 w)
    (hv0 : Set.EqOn v 0 (frontier (Ω : Set (ConformalOpen hf)))) :
    ∫ x in (Ω : Set (ConformalOpen hf)),
        v x * (-TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, Eucl n) w x)
        ∂TauCeti.riemannianVolume 𝓘(ℝ, Eucl n) (ConformalOpen hf) =
      ∫ x in (Ω : Set (ConformalOpen hf)),
        inner ℝ (TauCeti.Manifold.mgradient 𝓘(ℝ, Eucl n) v x)
          (TauCeti.Manifold.mgradient 𝓘(ℝ, Eucl n) w x)
        ∂TauCeti.riemannianVolume 𝓘(ℝ, Eucl n) (ConformalOpen hf) := by
  have hgradw : ContMDiff 𝓘(ℝ, Eucl n) (𝓘(ℝ, Eucl n)).tangent 1
      (fun x ↦ (⟨x, TauCeti.Manifold.mgradient 𝓘(ℝ, Eucl n) w x⟩ :
        TangentBundle 𝓘(ℝ, Eucl n) (ConformalOpen hf))) := by
    simpa only [one_add_one_eq_two] using
      TauCeti.Manifold.contMDiff_mgradient (I := 𝓘(ℝ, Eucl n)) (n := 1) (f := w) hw
  have hd := hdiv v (TauCeti.Manifold.mgradient 𝓘(ℝ, Eucl n) w)
    (hv.of_le (by norm_num)) hv0 hgradw
  have hneg : ∫ x in (Ω : Set (ConformalOpen hf)),
      v x * (-TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, Eucl n) w x)
      ∂TauCeti.riemannianVolume 𝓘(ℝ, Eucl n) (ConformalOpen hf) =
      -∫ x in (Ω : Set (ConformalOpen hf)),
        v x * TauCeti.Manifold.divergence 𝓘(ℝ, Eucl n)
          (TauCeti.Manifold.mgradient 𝓘(ℝ, Eucl n) w) x
        ∂TauCeti.riemannianVolume 𝓘(ℝ, Eucl n) (ConformalOpen hf) := by
    rw [← integral_neg]
    refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ ?_
    rw [TauCeti.Manifold.laplaceBeltrami_def]
    ring
  rw [hneg, hd, neg_neg]
  refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ ?_
  rw [← TauCeti.Manifold.inner_mgradient]

/-- **Green's second identity (symmetry of `-Δ̃`) on `Ω`** for `C²` functions vanishing on
`∂Ω`. -/
theorem green_symm_on_domain (Ω : Opens (ConformalOpen hf))
    (hdiv : ∀ (v : ConformalOpen hf → ℝ)
        (X : (x : ConformalOpen hf) → TangentSpace 𝓘(ℝ, Eucl n) x),
      ContMDiff 𝓘(ℝ, Eucl n) 𝓘(ℝ) 1 v →
      Set.EqOn v 0 (frontier (Ω : Set (ConformalOpen hf))) →
      ContMDiff 𝓘(ℝ, Eucl n) (𝓘(ℝ, Eucl n)).tangent 1
        (fun x ↦ (⟨x, X x⟩ : TangentBundle 𝓘(ℝ, Eucl n) (ConformalOpen hf))) →
      ∫ x in (Ω : Set (ConformalOpen hf)),
          v x * TauCeti.Manifold.divergence 𝓘(ℝ, Eucl n) X x
          ∂TauCeti.riemannianVolume 𝓘(ℝ, Eucl n) (ConformalOpen hf) =
        -∫ x in (Ω : Set (ConformalOpen hf)), mvfderiv 𝓘(ℝ, Eucl n) v x (X x)
          ∂TauCeti.riemannianVolume 𝓘(ℝ, Eucl n) (ConformalOpen hf))
    {v w : ConformalOpen hf → ℝ}
    (hv : ContMDiff 𝓘(ℝ, Eucl n) 𝓘(ℝ) 2 v)
    (hw : ContMDiff 𝓘(ℝ, Eucl n) 𝓘(ℝ) 2 w)
    (hv0 : Set.EqOn v 0 (frontier (Ω : Set (ConformalOpen hf))))
    (hw0 : Set.EqOn w 0 (frontier (Ω : Set (ConformalOpen hf)))) :
    ∫ x in (Ω : Set (ConformalOpen hf)),
        v x * (-TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, Eucl n) w x)
        ∂TauCeti.riemannianVolume 𝓘(ℝ, Eucl n) (ConformalOpen hf) =
      ∫ x in (Ω : Set (ConformalOpen hf)),
        w x * (-TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, Eucl n) v x)
        ∂TauCeti.riemannianVolume 𝓘(ℝ, Eucl n) (ConformalOpen hf) := by
  rw [green_identity_on_domain Ω hdiv hv hw hv0, green_identity_on_domain Ω hdiv hw hv hw0]
  refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ real_inner_comm _ _

end DomainGreen

/-! ### Proposition 1.1 (`\label{theorem 1}` / `\label{the first result}`) -/

section Proposition1_1

private lemma continuous_finset_sum_univ {α ι : Type*} [TopologicalSpace α] [Fintype ι]
    {g : ι → α → ℝ} (hg : ∀ j, Continuous (g j)) :
    Continuous (fun x ↦ ∑ j : ι, g j x) := by
  classical
  have h : ∀ s : Finset ι, Continuous (fun x ↦ ∑ j ∈ s, g j x) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [continuous_const]
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hg a).add ih
  exact h Finset.univ

private lemma integral_finset_sum_univ {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    {μ : Measure α} {g : ι → α → ℝ} (hg : ∀ j, Integrable (g j) μ) :
    ∫ x, (∑ j : ι, g j x) ∂μ = ∑ j : ι, ∫ x, g j x ∂μ := by
  classical
  have h : ∀ s : Finset ι, ∫ x, (∑ j ∈ s, g j x) ∂μ = ∑ j ∈ s, ∫ x, g j x ∂μ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      have hsum : ∀ t : Finset ι, Integrable (fun x ↦ ∑ j ∈ t, g j x) μ := by
        intro t
        induction t using Finset.induction_on with
        | empty => simp
        | insert b t hb iht =>
          simp_rw [Finset.sum_insert hb]
          exact (hg b).add iht
      rw [integral_add (hg a) (hsum s), ih]
  exact h Finset.univ

private lemma setIntegral_add_cont {α : Type*} [MeasurableSpace α] [TopologicalSpace α]
    [T2Space α] [BorelSpace α] {μ : Measure α} [IsFiniteMeasureOnCompacts μ]
    {s : Set α} (hs : IsCompact (closure s))
    {f g : α → ℝ} (hf : Continuous f) (hg : Continuous g) :
    ∫ x in s, (f x + g x) ∂μ = (∫ x in s, f x ∂μ) + ∫ x in s, g x ∂μ :=
  integral_add ((hf.continuousOn.integrableOn_compact hs).mono_set subset_closure)
    ((hg.continuousOn.integrableOn_compact hs).mono_set subset_closure)

private lemma setIntegral_sub_cont {α : Type*} [MeasurableSpace α] [TopologicalSpace α]
    [T2Space α] [BorelSpace α] {μ : Measure α} [IsFiniteMeasureOnCompacts μ]
    {s : Set α} (hs : IsCompact (closure s))
    {f g : α → ℝ} (hf : Continuous f) (hg : Continuous g) :
    ∫ x in s, (f x - g x) ∂μ = (∫ x in s, f x ∂μ) - ∫ x in s, g x ∂μ :=
  integral_sub ((hf.continuousOn.integrableOn_compact hs).mono_set subset_closure)
    ((hg.continuousOn.integrableOn_compact hs).mono_set subset_closure)

/-- **Proposition 1.1** (`arXiv:2412.15643`, Proposition 1.1 / Equation `(1.6)`):
on a conformally flat domain `(U, g̃)` (`g̃ = e^(2f) g`), for a bounded smooth domain `Ω ⊆ U`,
Dirichlet eigenvalues `lam 0, …, lam k` (`lam i ≤ lam k`), and `L²(Ω, dV_{g̃})`-orthonormal
eigenfunctions `u 0, …, u (k - 1)` of `-Δ̃`, every Euclidean coordinate `p : Fin n` satisfies
`∑ i, (lam k - lam i)^2 * ∫_Ω x_p u_i (-coordGradTerm p u_i) ≤`
`∑ i, (lam k - lam i) * ∫_Ω (coordGradTerm p u_i)^2`. -/
theorem proposition_1_1 {n : ℕ} {U : Opens (Eucl n)} {f : U → ℝ}
    (hf : ContMDiff 𝓘(ℝ, Eucl n) 𝓘(ℝ) ∞ f)
    (Ω : Opens (ConformalOpen hf))
    (hΩ_compact : IsCompact (closure (Ω : Set (ConformalOpen hf))))
    (hdiv : ∀ (v : ConformalOpen hf → ℝ)
        (X : (x : ConformalOpen hf) → TangentSpace 𝓘(ℝ, Eucl n) x),
      ContMDiff 𝓘(ℝ, Eucl n) 𝓘(ℝ) 1 v →
      Set.EqOn v 0 (frontier (Ω : Set (ConformalOpen hf))) →
      ContMDiff 𝓘(ℝ, Eucl n) (𝓘(ℝ, Eucl n)).tangent 1
        (fun x ↦ (⟨x, X x⟩ : TangentBundle 𝓘(ℝ, Eucl n) (ConformalOpen hf))) →
      ∫ x in (Ω : Set (ConformalOpen hf)),
          v x * TauCeti.Manifold.divergence 𝓘(ℝ, Eucl n) X x
          ∂TauCeti.riemannianVolume 𝓘(ℝ, Eucl n) (ConformalOpen hf) =
        -∫ x in (Ω : Set (ConformalOpen hf)), mvfderiv 𝓘(ℝ, Eucl n) v x (X x)
          ∂TauCeti.riemannianVolume 𝓘(ℝ, Eucl n) (ConformalOpen hf))
    {k : ℕ} (lam : Fin (k + 1) → ℝ)
    (hlam_le : ∀ i : Fin k, lam i.castSucc ≤ lam (Fin.last k))
    (u : Fin k → ConformalOpen hf → ℝ)
    (hu_smooth : ∀ i, ContMDiff 𝓘(ℝ, Eucl n) 𝓘(ℝ) 2 (u i))
    (hu_bdry : ∀ i, Set.EqOn (u i) 0 (frontier (Ω : Set (ConformalOpen hf))))
    (hu_eig : ∀ i, ∀ x ∈ (Ω : Set (ConformalOpen hf)),
      TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, Eucl n) (u i) x = -lam i.castSucc * u i x)
    (hu_ortho : ∀ i j,
      ∫ x in (Ω : Set (ConformalOpen hf)), u i x * u j x
        ∂TauCeti.riemannianVolume 𝓘(ℝ, Eucl n) (ConformalOpen hf) = if i = j then 1 else 0)
    (hrayleigh : ∀ v : ConformalOpen hf → ℝ,
      ContMDiff 𝓘(ℝ, Eucl n) 𝓘(ℝ) 2 v →
      Set.EqOn v 0 (frontier (Ω : Set (ConformalOpen hf))) →
      (∀ j : Fin k, ∫ x in (Ω : Set (ConformalOpen hf)), v x * u j x
        ∂TauCeti.riemannianVolume 𝓘(ℝ, Eucl n) (ConformalOpen hf) = 0) →
      lam (Fin.last k) * ∫ x in (Ω : Set (ConformalOpen hf)), v x ^ 2
          ∂TauCeti.riemannianVolume 𝓘(ℝ, Eucl n) (ConformalOpen hf) ≤
        ∫ x in (Ω : Set (ConformalOpen hf)),
          v x * (-TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, Eucl n) v x)
          ∂TauCeti.riemannianVolume 𝓘(ℝ, Eucl n) (ConformalOpen hf))
    (p : Fin n) :
    ∑ i : Fin k, (lam (Fin.last k) - lam i.castSucc) ^ 2 *
        ∫ x in (Ω : Set (ConformalOpen hf)),
          coordFun hf p x * u i x * (-coordGradTerm hf p (u i) x)
          ∂TauCeti.riemannianVolume 𝓘(ℝ, Eucl n) (ConformalOpen hf) ≤
      ∑ i : Fin k, (lam (Fin.last k) - lam i.castSucc) *
        ∫ x in (Ω : Set (ConformalOpen hf)), (coordGradTerm hf p (u i) x) ^ 2
          ∂TauCeti.riemannianVolume 𝓘(ℝ, Eucl n) (ConformalOpen hf) := by
  have : T2Space (ConformalOpen hf) :=
    (TauCeti.WithMetric.homeomorph (conformalMetricOpen hf)).symm.t2Space
  let dV := TauCeti.riemannianVolume 𝓘(ℝ, Eucl n) (ConformalOpen hf)
  let sΩ : Set (ConformalOpen hf) := (Ω : Set (ConformalOpen hf))
  have hsΩ : MeasurableSet sΩ := Ω.isOpen.measurableSet
  have hint_cont : ∀ {g : ConformalOpen hf → ℝ}, Continuous g → IntegrableOn g sΩ dV :=
    fun hg ↦ (hg.continuousOn.integrableOn_compact hΩ_compact).mono_set subset_closure
  let xp : ConformalOpen hf → ℝ := coordFun hf p
  have hxp_smooth : ContMDiff 𝓘(ℝ, Eucl n) 𝓘(ℝ) 2 xp :=
    (contMDiff_coordFun hf p).of_le (by norm_num)
  -- Coefficients `a i j = ∫_Ω x_p u_i u_j dV`,
  -- `r i j = ∫_Ω u_j (2 ⟪∇̃ x_p, ∇̃ u_i⟫ + (Δ̃ x_p) u_i) dV`,
  -- and `g i = 2 ⟪∇̃ x_p, ∇̃ u_i⟫ + (Δ̃ x_p) u_i = coordGradTerm hf p (u i)`.
  let a : Fin k → Fin k → ℝ := fun i j ↦ ∫ x in sΩ, xp x * u i x * u j x ∂dV
  let g : Fin k → ConformalOpen hf → ℝ := fun i x ↦ coordGradTerm hf p (u i) x
  let r : Fin k → Fin k → ℝ := fun i j ↦ ∫ x in sΩ, u j x * g i x ∂dV
  -- Trial functions `φ i = x_p u_i - ∑_j a_{ij} u_j`.
  let φ : Fin k → ConformalOpen hf → ℝ :=
    fun i x ↦ xp x * u i x - ∑ j : Fin k, a i j * u j x
  have hg_cont : ∀ i, Continuous (g i) := by
    intro i
    have h1 := TauCeti.Manifold.continuous_inner_mgradient
      (I := 𝓘(ℝ, Eucl n)) (hxp_smooth.of_le (by norm_num)) ((hu_smooth i).of_le (by norm_num))
    have h2 := TauCeti.Manifold.continuous_laplaceBeltrami (I := 𝓘(ℝ, Eucl n)) hxp_smooth
    have heq : g i = fun x ↦ 2 * inner ℝ (TauCeti.Manifold.mgradient 𝓘(ℝ, Eucl n) xp x)
        (TauCeti.Manifold.mgradient 𝓘(ℝ, Eucl n) (u i) x) +
        TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, Eucl n) xp x * u i x :=
      funext fun x ↦ coordGradTerm_eq_laplaceBeltrami_add hf p (u i) x
    rw [heq]
    exact (continuous_const.mul h1).add (h2.mul (hu_smooth i).continuous)
  have hφ_smooth : ∀ i, ContMDiff 𝓘(ℝ, Eucl n) 𝓘(ℝ) 2 (φ i) := by
    intro i
    refine (hxp_smooth.mul (hu_smooth i)).sub ?_
    refine ContMDiff.sum fun j _ ↦ contMDiff_const.mul (hu_smooth j)
  have hφ_bdry : ∀ i, Set.EqOn (φ i) 0 (frontier sΩ) := by
    intro i x hx
    simp only [φ, Pi.zero_apply, hu_bdry i hx, mul_zero, zero_sub, neg_eq_zero]
    exact Finset.sum_eq_zero fun j _ ↦ by simp [hu_bdry j hx]
  have ha_symm : ∀ i j, a i j = a j i := fun i j ↦
    setIntegral_congr_fun hsΩ fun x _ ↦ by ring
  -- Orthogonality `∫_Ω u_j φ_i = 0`.
  have hφ_ortho : ∀ i j, ∫ x in sΩ, φ i x * u j x ∂dV = 0 := by
    intro i j
    have hsplit : ∀ x, φ i x * u j x =
        xp x * u i x * u j x - ∑ m : Fin k, a i m * (u m x * u j x) := fun x ↦ by
      simp only [φ, sub_mul, Finset.sum_mul, mul_assoc]
    simp_rw [hsplit]
    rw [setIntegral_sub_cont (s := sΩ) hΩ_compact
        (f := fun x ↦ xp x * u i x * u j x)
        (g := fun x ↦ ∑ m : Fin k, a i m * (u m x * u j x))
        ((hxp_smooth.continuous.mul (hu_smooth i).continuous).mul (hu_smooth j).continuous)
        (continuous_finset_sum_univ fun m ↦
          continuous_const.mul ((hu_smooth m).continuous.mul (hu_smooth j).continuous)),
      integral_finset_sum_univ (g := fun m x ↦ a i m * (u m x * u j x)) fun m ↦
        hint_cont (continuous_const.mul ((hu_smooth m).continuous.mul (hu_smooth j).continuous))]
    have hsum_ortho :
        (∑ m : Fin k, ∫ x in sΩ, a i m * (u m x * u j x) ∂dV) = a i j := by
      rw [Finset.sum_eq_single j]
      · rw [MeasureTheory.integral_const_mul]
        dsimp only [dV, sΩ]
        rw [hu_ortho j j]
        simp
      · intro m _ hmj
        rw [MeasureTheory.integral_const_mul]
        dsimp only [dV, sΩ]
        rw [hu_ortho m j]
        simp [hmj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [hsum_ortho, sub_self]
  -- Pointwise Laplacian of `φ_i`: `Δ̃ φ_i = g_i - λ_i x_p u_i + ∑_j a_{ij} λ_j u_j`.
  have hΔφ : ∀ i, ∀ x ∈ sΩ,
      TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, Eucl n) (φ i) x =
        g i x - lam i.castSucc * (xp x * u i x) +
          ∑ j : Fin k, a i j * (lam j.castSucc * u j x) := by
    intro i x hx
    have hsum_smooth : ContMDiff 𝓘(ℝ, Eucl n) 𝓘(ℝ) 2
        (fun z ↦ ∑ j : Fin k, a i j * u j z) :=
      ContMDiff.sum fun j _ ↦ contMDiff_const.mul (hu_smooth j)
    have hsub : TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, Eucl n) (φ i) x =
        TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, Eucl n) (xp * u i) x -
          TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, Eucl n) (fun z ↦ ∑ j : Fin k, a i j * u j z) x :=
      TauCeti.Manifold.laplaceBeltrami_sub 𝓘(ℝ, Eucl n) (hxp_smooth.mul (hu_smooth i))
        hsum_smooth x
    have hsum_lap :
        TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, Eucl n) (fun z ↦ ∑ j : Fin k, a i j * u j z) x =
          ∑ j : Fin k, a i j * (-lam j.castSucc * u j x) := by
      have hterm : ∀ j : Fin k,
          TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, Eucl n) (fun z ↦ a i j * u j z) x =
            a i j * (-lam j.castSucc * u j x) := by
        intro j
        have hsmul : (fun z ↦ a i j * u j z) = a i j • u j := rfl
        rw [hsmul, TauCeti.Manifold.laplaceBeltrami_smul 𝓘(ℝ, Eucl n) _ (hu_smooth j) x,
          hu_eig j x hx]
      have hfin_lap : ∀ (s : Finset (Fin k)),
          TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, Eucl n) (fun z ↦ ∑ j ∈ s, a i j * u j z) x =
            ∑ j ∈ s, TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, Eucl n) (fun z ↦ a i j * u j z) x := by
        intro s
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert m s hm ih =>
          have hm_c : ContMDiff 𝓘(ℝ, Eucl n) 𝓘(ℝ) 2 (fun z : ConformalOpen hf ↦ a i m * u m z) :=
            contMDiff_const.mul (hu_smooth m)
          have hs_c : ContMDiff 𝓘(ℝ, Eucl n) 𝓘(ℝ) 2
              (fun z : ConformalOpen hf ↦ ∑ j ∈ s, a i j * u j z) :=
            ContMDiff.sum fun j _ ↦ contMDiff_const.mul (hu_smooth j)
          have hadd : (fun z : ConformalOpen hf ↦ ∑ j ∈ insert m s, a i j * u j z) =
              (fun z ↦ a i m * u m z) + (fun z ↦ ∑ j ∈ s, a i j * u j z) :=
            funext fun z ↦ by simp [Finset.sum_insert hm]
          rw [hadd, TauCeti.Manifold.laplaceBeltrami_add 𝓘(ℝ, Eucl n) hm_c hs_c x,
            Finset.sum_insert hm, ih]
      rw [hfin_lap]
      refine Finset.sum_congr rfl fun j _ ↦ hterm j
    rw [hsub, TauCeti.Manifold.laplaceBeltrami_mul 𝓘(ℝ, Eucl n) hxp_smooth (hu_smooth i) x,
      hu_eig i x hx, hsum_lap]
    simp only [g, xp, coordGradTerm_eq_laplaceBeltrami_add, mul_neg, neg_mul,
      Finset.sum_neg_distrib]
    ring
  -- Equation `(3.1)`: `∫_Ω φ_i (-Δ̃ φ_i) = λ_i ∫_Ω φ_i^2 - ∫_Ω φ_i g_i`.
  have h3_1 : ∀ i,
      ∫ x in sΩ, φ i x * (-TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, Eucl n) (φ i) x) ∂dV =
        lam i.castSucc * ∫ x in sΩ, (φ i x) ^ 2 ∂dV - ∫ x in sΩ, φ i x * g i x ∂dV := by
    intro i
    have hint1 : ∫ x in sΩ, φ i x * (-TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, Eucl n) (φ i) x) ∂dV =
        ∫ x in sΩ, (lam i.castSucc * (φ i x ^ 2) - φ i x * g i x +
          ∑ j : Fin k, (a i j * (lam i.castSucc - lam j.castSucc)) * (φ i x * u j x)) ∂dV := by
      refine setIntegral_congr_fun hsΩ fun x hx ↦ ?_
      rw [hΔφ i x hx]
      dsimp only [φ]
      have hsum_eq :
          ∑ j : Fin k, (a i j * (lam i.castSucc - lam j.castSucc)) *
            ((xp x * u i x - ∑ m : Fin k, a i m * u m x) * u j x) =
          (xp x * u i x - ∑ m : Fin k, a i m * u m x) *
            (lam i.castSucc * ∑ j : Fin k, a i j * u j x -
              ∑ j : Fin k, a i j * (lam j.castSucc * u j x)) := by
        rw [mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsum_eq]
      ring
    have hc_a : Continuous (fun x ↦ lam i.castSucc * (φ i x ^ 2)) :=
      continuous_const.mul ((hφ_smooth i).continuous.pow 2)
    have hc_b : Continuous (fun x ↦ φ i x * g i x) :=
      (hφ_smooth i).continuous.mul (hg_cont i)
    have hc_ab : Continuous (fun x ↦ lam i.castSucc * (φ i x ^ 2) - φ i x * g i x) :=
      hc_a.sub hc_b
    have hc_c : Continuous (fun x ↦
        ∑ j : Fin k, (a i j * (lam i.castSucc - lam j.castSucc)) * (φ i x * u j x)) :=
      continuous_finset_sum_univ fun j ↦
        continuous_const.mul ((hφ_smooth i).continuous.mul (hu_smooth j).continuous)
    rw [hint1, setIntegral_add_cont (s := sΩ) hΩ_compact hc_ab hc_c,
      setIntegral_sub_cont (s := sΩ) hΩ_compact hc_a hc_b,
      integral_finset_sum_univ (g := fun j x ↦
        (a i j * (lam i.castSucc - lam j.castSucc)) * (φ i x * u j x)) fun j ↦
        hint_cont (continuous_const.mul ((hφ_smooth i).continuous.mul (hu_smooth j).continuous))]
    simp_rw [integral_const_mul, hφ_ortho i, mul_zero, Finset.sum_const_zero, add_zero]
  -- Skew-symmetry identity `r_{ij} = (λ_i - λ_j) a_{ij}` and `r_{ij} = -r_{ji}` (lines 242–258).
  have hr_eq : ∀ i j, r i j = (lam i.castSucc - lam j.castSucc) * a i j := by
    intro i j
    have hsym := green_symm_on_domain Ω hdiv (hxp_smooth.mul (hu_smooth i)) (hu_smooth j)
      (fun x hx ↦ by simp [Pi.mul_apply, hu_bdry i hx]) (hu_bdry j)
    change ∫ x in sΩ, (xp x * u i x) *
        (-TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, Eucl n) (u j) x) ∂dV =
      ∫ x in sΩ, u j x *
        (-TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, Eucl n) (xp * u i) x) ∂dV at hsym
    have hlhs : ∫ x in sΩ, (xp x * u i x) *
        (-TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, Eucl n) (u j) x) ∂dV =
        lam j.castSucc * a i j := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun hsΩ fun x hx ↦ ?_
      rw [hu_eig j x hx]
      ring
    have hrhs : ∫ x in sΩ, u j x *
        (-TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, Eucl n) (xp * u i) x) ∂dV =
        lam i.castSucc * a i j - r i j := by
      have hcongr : ∫ x in sΩ, u j x *
          (-TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, Eucl n) (xp * u i) x) ∂dV =
          ∫ x in sΩ, (lam i.castSucc * (xp x * u i x * u j x) - u j x * g i x) ∂dV := by
        refine setIntegral_congr_fun hsΩ fun x hx ↦ ?_
        rw [TauCeti.Manifold.laplaceBeltrami_mul 𝓘(ℝ, Eucl n) hxp_smooth (hu_smooth i) x,
          hu_eig i x hx]
        simp only [g, coordGradTerm_eq_laplaceBeltrami_add]
        ring
      rw [hcongr, setIntegral_sub_cont (s := sΩ) hΩ_compact
        (f := fun x ↦ lam i.castSucc * (xp x * u i x * u j x))
        (g := fun x ↦ u j x * g i x)
        (continuous_const.mul ((hxp_smooth.continuous.mul
          (hu_smooth i).continuous).mul (hu_smooth j).continuous))
        ((hu_smooth j).continuous.mul (hg_cont i))]
      simp only [a, r, integral_const_mul]
    linarith
  have hr_skew : ∀ i j, r i j = -r j i := by
    intro i j
    rw [hr_eq i j, hr_eq j i, ha_symm i j]
    ring
  -- Equation `(3.3)`: `(λ_k - λ_i) ‖φ_i‖² ≤ -∫_Ω x_p u_i g_i + ∑_j (λ_i - λ_j) a_{ij}²`.
  have h3_3 : ∀ i,
      (lam (Fin.last k) - lam i.castSucc) * ∫ x in sΩ, (φ i x) ^ 2 ∂dV ≤
        ∫ x in sΩ, xp x * u i x * (-g i x) ∂dV +
          ∑ j : Fin k, (lam i.castSucc - lam j.castSucc) * (a i j) ^ 2 := by
    intro i
    have hrr := hrayleigh (φ i) (hφ_smooth i) (hφ_bdry i) (hφ_ortho i)
    rw [h3_1 i] at hrr
    have hφg : -∫ x in sΩ, φ i x * g i x ∂dV =
        ∫ x in sΩ, xp x * u i x * (-g i x) ∂dV + ∑ j : Fin k, a i j * r i j := by
      have hcongr : ∫ x in sΩ, φ i x * g i x ∂dV =
          ∫ x in sΩ, (-(xp x * u i x * (-g i x)) - ∑ j : Fin k, a i j * (u j x * g i x)) ∂dV := by
        refine setIntegral_congr_fun hsΩ fun x _ ↦ ?_
        simp only [φ, sub_mul, Finset.sum_mul, mul_assoc]
        ring
      rw [hcongr, setIntegral_sub_cont (s := sΩ) hΩ_compact
        (f := fun x ↦ -(xp x * u i x * (-g i x)))
        (g := fun x ↦ ∑ j : Fin k, a i j * (u j x * g i x))
        ((hxp_smooth.continuous.mul (hu_smooth i).continuous).mul (hg_cont i).neg).neg
        (continuous_finset_sum_univ fun j ↦
          continuous_const.mul ((hu_smooth j).continuous.mul (hg_cont i))),
        integral_finset_sum_univ (g := fun j x ↦ a i j * (u j x * g i x)) fun j ↦
          hint_cont (continuous_const.mul ((hu_smooth j).continuous.mul (hg_cont i))),
        integral_neg]
      simp only [r, integral_const_mul]
      ring
    have har : ∑ j : Fin k, a i j * r i j =
        ∑ j : Fin k, (lam i.castSucc - lam j.castSucc) * (a i j) ^ 2 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hr_eq i j]
      ring
    linarith
  -- Equation `(3.4)` + Cauchy–Schwarz for each `i : Fin k` (lines 260–275):
  -- For `c = λ_k - λ_i ≥ 0`,
  -- `c^2 (-2 ∫_Ω φ_i g_i) ≤ c^3 ∫_Ω φ_i^2 + c ∫_Ω (g_i - ∑_j r_{ij} u_j)^2`.
  have hcs_i : ∀ i : Fin k,
      (lam (Fin.last k) - lam i.castSucc) ^ 2 *
          (2 * ∫ x in sΩ, xp x * u i x * (-g i x) ∂dV + 2 * ∑ j : Fin k, a i j * r i j) ≤
        (lam (Fin.last k) - lam i.castSucc) ^ 2 *
          (∫ x in sΩ, xp x * u i x * (-g i x) ∂dV +
            ∑ j : Fin k, (lam i.castSucc - lam j.castSucc) * (a i j) ^ 2) +
        (lam (Fin.last k) - lam i.castSucc) *
          (∫ x in sΩ, (g i x) ^ 2 ∂dV - ∑ j : Fin k, (r i j) ^ 2) := by
    intro i
    set c := lam (Fin.last k) - lam i.castSucc
    have hc : 0 ≤ c := sub_nonneg.mpr (hlam_le i)
    let ψ : ConformalOpen hf → ℝ := fun x ↦ g i x - ∑ j : Fin k, r i j * u j x
    have hψ_cont : Continuous ψ :=
      (hg_cont i).sub
        (continuous_finset_sum_univ fun j ↦ continuous_const.mul (hu_smooth j).continuous)
    have hφ_ortho_sum : ∫ x in sΩ, φ i x * (∑ j : Fin k, r i j * u j x) ∂dV = 0 := by
      have heq : (fun x ↦ φ i x * (∑ j : Fin k, r i j * u j x)) =
          fun x ↦ ∑ j : Fin k, r i j * (φ i x * u j x) := by
        ext x; simp only [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [heq, integral_finset_sum_univ (g := fun j x ↦ r i j * (φ i x * u j x)) fun j ↦
        hint_cont (continuous_const.mul ((hφ_smooth i).continuous.mul (hu_smooth j).continuous))]
      simp_rw [integral_const_mul, hφ_ortho i, mul_zero, Finset.sum_const_zero]
    have hlhs_id :
        2 * ∫ x in sΩ, xp x * u i x * (-g i x) ∂dV + 2 * ∑ j : Fin k, a i j * r i j =
          -2 * ∫ x in sΩ, φ i x * ψ x ∂dV := by
      have h1 : -2 * ∫ x in sΩ, φ i x * g i x ∂dV =
          2 * ∫ x in sΩ, xp x * u i x * (-g i x) ∂dV + 2 * ∑ j : Fin k, a i j * r i j := by
        have hcongr : ∫ x in sΩ, φ i x * g i x ∂dV =
            ∫ x in sΩ, (-(xp x * u i x * (-g i x)) - ∑ j : Fin k, a i j * (u j x * g i x)) ∂dV := by
          refine setIntegral_congr_fun hsΩ fun x _ ↦ ?_
          simp only [φ, sub_mul, Finset.sum_mul, mul_assoc]; ring
        rw [hcongr, setIntegral_sub_cont (s := sΩ) hΩ_compact
          (f := fun x ↦ -(xp x * u i x * (-g i x)))
          (g := fun x ↦ ∑ j : Fin k, a i j * (u j x * g i x))
          ((hxp_smooth.continuous.mul (hu_smooth i).continuous).mul (hg_cont i).neg).neg
          (continuous_finset_sum_univ fun j ↦
            continuous_const.mul ((hu_smooth j).continuous.mul (hg_cont i))),
          integral_finset_sum_univ (g := fun j x ↦ a i j * (u j x * g i x)) fun j ↦
            hint_cont (continuous_const.mul ((hu_smooth j).continuous.mul (hg_cont i))),
          integral_neg]
        simp only [r, integral_const_mul]
        ring
      have h2 : ∫ x in sΩ, φ i x * ψ x ∂dV = ∫ x in sΩ, φ i x * g i x ∂dV := by
        have hsub : ∀ x, φ i x * ψ x =
            φ i x * g i x - φ i x * (∑ j : Fin k, r i j * u j x) := fun x ↦ by
          simp only [ψ, mul_sub]
        simp_rw [hsub]
        rw [setIntegral_sub_cont (s := sΩ) hΩ_compact
          (f := fun x ↦ φ i x * g i x)
          (g := fun x ↦ φ i x * (∑ j : Fin k, r i j * u j x))
          ((hφ_smooth i).continuous.mul (hg_cont i))
          ((hφ_smooth i).continuous.mul
            (continuous_finset_sum_univ fun j ↦
              continuous_const.mul (hu_smooth j).continuous)),
          hφ_ortho_sum, sub_zero]
      rw [h2, h1]
    have hψ_sq : ∫ x in sΩ, (ψ x) ^ 2 ∂dV =
        ∫ x in sΩ, (g i x) ^ 2 ∂dV - ∑ j : Fin k, (r i j) ^ 2 := by
      have hexp : ∀ x, (ψ x) ^ 2 = (g i x) ^ 2 -
          2 * ∑ j : Fin k, r i j * (u j x * g i x) +
          ∑ j : Fin k, ∑ m : Fin k, (r i j * r i m) * (u j x * u m x) := by
        intro x
        simp only [ψ, sq, sub_mul, mul_sub, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib,
          ← mul_assoc]
        have hswap : ∑ j : Fin k, ∑ m : Fin k, r i m * u m x * r i j * u j x =
            ∑ j : Fin k, ∑ m : Fin k, r i j * r i m * u j x * u m x := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring
        have hlin : (∑ j : Fin k, r i j * u j x * g i x) + (∑ j : Fin k, g i x * r i j * u j x) =
            ∑ j : Fin k, 2 * r i j * u j x * g i x := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hswap]
        linarith
      simp_rw [hexp]
      have hc_g2 : Continuous (fun x ↦ (g i x) ^ 2) := (hg_cont i).pow 2
      have hc_cross : Continuous (fun x ↦ 2 * ∑ j : Fin k, r i j * (u j x * g i x)) :=
        continuous_const.mul (continuous_finset_sum_univ fun j ↦
          continuous_const.mul ((hu_smooth j).continuous.mul (hg_cont i)))
      have hc_g2_sub :
          Continuous (fun x ↦ (g i x) ^ 2 - 2 * ∑ j : Fin k, r i j * (u j x * g i x)) :=
        hc_g2.sub hc_cross
      have hc_dbl : Continuous (fun x ↦
          ∑ j : Fin k, ∑ m : Fin k, (r i j * r i m) * (u j x * u m x)) :=
        continuous_finset_sum_univ fun j ↦ continuous_finset_sum_univ fun m ↦
          continuous_const.mul ((hu_smooth j).continuous.mul (hu_smooth m).continuous)
      rw [setIntegral_add_cont (s := sΩ) hΩ_compact hc_g2_sub hc_dbl,
        setIntegral_sub_cont (s := sΩ) hΩ_compact hc_g2 hc_cross,
        integral_const_mul,
        integral_finset_sum_univ (g := fun j x ↦ r i j * (u j x * g i x)) fun j ↦
          hint_cont (continuous_const.mul ((hu_smooth j).continuous.mul (hg_cont i))),
        integral_finset_sum_univ (g := fun j x ↦
          ∑ m : Fin k, (r i j * r i m) * (u j x * u m x)) fun j ↦
          hint_cont (continuous_finset_sum_univ fun m ↦
            continuous_const.mul ((hu_smooth j).continuous.mul (hu_smooth m).continuous))]
      simp_rw [integral_const_mul]
      have hdouble :
          ∑ j : Fin k, ∫ x in sΩ, (∑ m : Fin k, (r i j * r i m) * (u j x * u m x)) ∂dV =
            ∑ j : Fin k, (r i j) ^ 2 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [integral_finset_sum_univ (g := fun m x ↦ (r i j * r i m) * (u j x * u m x)) fun m ↦
          hint_cont (continuous_const.mul ((hu_smooth j).continuous.mul (hu_smooth m).continuous))]
        rw [Finset.sum_eq_single j]
        · rw [MeasureTheory.integral_const_mul]
          dsimp only [dV, sΩ]
          rw [hu_ortho j j]
          simp [sq]
        · intro m _ hmj
          rw [MeasureTheory.integral_const_mul]
          dsimp only [dV, sΩ]
          rw [hu_ortho j m]
          simp [hmj.symm]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      rw [hdouble]
      change ∫ x in (Ω : Set (ConformalOpen hf)), (g i x) ^ 2 ∂TauCeti.riemannianVolume 𝓘(ℝ, Eucl n)
          (ConformalOpen hf) -
        2 * ∑ j : Fin k, r i j * r i j + ∑ j : Fin k, (r i j) ^ 2 =
        ∫ x in (Ω : Set (ConformalOpen hf)), (g i x) ^ 2 ∂TauCeti.riemannianVolume 𝓘(ℝ, Eucl n)
          (ConformalOpen hf) - ∑ j : Fin k, (r i j) ^ 2
      simp_rw [← sq]
      linarith
    -- Pointwise square `c * (c * φ_i x + ψ x)^2 ≥ 0` avoids square roots.
    have hsq_nonneg : 0 ≤ ∫ x in sΩ, c * (c * φ i x + ψ x) ^ 2 ∂dV :=
      setIntegral_nonneg hsΩ fun x _ ↦ mul_nonneg hc (sq_nonneg _)
    have hsq_expand : ∫ x in sΩ, c * (c * φ i x + ψ x) ^ 2 ∂dV =
        c ^ 3 * ∫ x in sΩ, (φ i x) ^ 2 ∂dV +
          c ^ 2 * (2 * ∫ x in sΩ, φ i x * ψ x ∂dV) +
          c * ∫ x in sΩ, (ψ x) ^ 2 ∂dV := by
      have heq : ∀ x, c * (c * φ i x + ψ x) ^ 2 =
          c ^ 3 * (φ i x) ^ 2 + (c ^ 2 * (2 * (φ i x * ψ x)) + c * (ψ x) ^ 2) := fun x ↦ by ring
      simp_rw [heq]
      have hc1 : Continuous (fun x ↦ c ^ 3 * (φ i x) ^ 2) :=
        continuous_const.mul ((hφ_smooth i).continuous.pow 2)
      have hc2 : Continuous (fun x ↦ c ^ 2 * (2 * (φ i x * ψ x))) :=
        continuous_const.mul (continuous_const.mul ((hφ_smooth i).continuous.mul hψ_cont))
      have hc3' : Continuous (fun x ↦ c * (ψ x) ^ 2) :=
        continuous_const.mul (hψ_cont.pow 2)
      have hc23 : Continuous (fun x ↦ c ^ 2 * (2 * (φ i x * ψ x)) + c * (ψ x) ^ 2) :=
        hc2.add hc3'
      rw [setIntegral_add_cont hΩ_compact hc1 hc23,
        setIntegral_add_cont hΩ_compact hc2 hc3']
      simp only [integral_const_mul, add_assoc]
      rfl
    rw [hlhs_id, ← hψ_sq]
    have hc3 : c ^ 3 * ∫ x in sΩ, (φ i x) ^ 2 ∂dV ≤
        c ^ 2 * (∫ x in sΩ, xp x * u i x * (-g i x) ∂dV +
          ∑ j : Fin k, (lam i.castSucc - lam j.castSucc) * (a i j) ^ 2) := by
      calc c ^ 3 * ∫ x in sΩ, (φ i x) ^ 2 ∂dV
          = c ^ 2 * (c * ∫ x in sΩ, (φ i x) ^ 2 ∂dV) := by ring
        _ ≤ c ^ 2 * (∫ x in sΩ, xp x * u i x * (-g i x) ∂dV +
              ∑ j : Fin k, (lam i.castSucc - lam j.castSucc) * (a i j) ^ 2) :=
            mul_le_mul_of_nonneg_left (h3_3 i) (sq_nonneg c)
    linarith
  -- Sum over `i : Fin k` and use skew-symmetry of `a_{ij} r_{ij}` and `(λ_i - λ_j) a_{ij}^2`
  -- (Equations `(3.5)`–`(3.8)`).
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hcs_i i
  simp only [mul_add, Finset.sum_add_distrib] at hsum
  have hskew_ar :
      ∑ i : Fin k, (lam (Fin.last k) - lam i.castSucc) ^ 2 *
          ∑ j : Fin k, a i j * r i j =
        ∑ i : Fin k, ∑ j : Fin k,
          (lam (Fin.last k) - lam i.castSucc) * (lam j.castSucc - lam i.castSucc) *
            a i j * r i j := by
    have hzero_symm :
        ∑ i : Fin k, ∑ j : Fin k,
          (lam (Fin.last k) - lam i.castSucc) * (lam (Fin.last k) - lam j.castSucc) *
            a i j * r i j = 0 := by
      have hswap :
          ∑ i : Fin k, ∑ j : Fin k,
            (lam (Fin.last k) - lam i.castSucc) * (lam (Fin.last k) - lam j.castSucc) *
              a i j * r i j =
          -(∑ i : Fin k, ∑ j : Fin k,
            (lam (Fin.last k) - lam i.castSucc) * (lam (Fin.last k) - lam j.castSucc) *
              a i j * r i j) := by
        conv_lhs => rw [Finset.sum_comm]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [ha_symm j i, hr_skew j i]
        ring
      linarith
    have hdecomp :
        ∑ i : Fin k, (lam (Fin.last k) - lam i.castSucc) ^ 2 *
            ∑ j : Fin k, a i j * r i j =
          (∑ i : Fin k, ∑ j : Fin k,
            (lam (Fin.last k) - lam i.castSucc) * (lam (Fin.last k) - lam j.castSucc) *
              a i j * r i j) +
          (∑ i : Fin k, ∑ j : Fin k,
            (lam (Fin.last k) - lam i.castSucc) * (lam j.castSucc - lam i.castSucc) *
              a i j * r i j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hdecomp, hzero_symm, zero_add]
  have hskew_a2 :
      ∑ i : Fin k, (lam (Fin.last k) - lam i.castSucc) ^ 2 *
          ∑ j : Fin k, (lam i.castSucc - lam j.castSucc) * (a i j) ^ 2 =
        -∑ i : Fin k, ∑ j : Fin k,
          (lam (Fin.last k) - lam i.castSucc) * (lam j.castSucc - lam i.castSucc) ^ 2 *
            (a i j) ^ 2 := by
    have hzero_symm :
        ∑ i : Fin k, ∑ j : Fin k,
          (lam (Fin.last k) - lam i.castSucc) * (lam (Fin.last k) - lam j.castSucc) *
            (lam i.castSucc - lam j.castSucc) * (a i j) ^ 2 = 0 := by
      have hswap :
          ∑ i : Fin k, ∑ j : Fin k,
            (lam (Fin.last k) - lam i.castSucc) * (lam (Fin.last k) - lam j.castSucc) *
              (lam i.castSucc - lam j.castSucc) * (a i j) ^ 2 =
          -(∑ i : Fin k, ∑ j : Fin k,
            (lam (Fin.last k) - lam i.castSucc) * (lam (Fin.last k) - lam j.castSucc) *
              (lam i.castSucc - lam j.castSucc) * (a i j) ^ 2) := by
        conv_lhs => rw [Finset.sum_comm]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [ha_symm j i]
        ring
      linarith
    have hdecomp :
        ∑ i : Fin k, (lam (Fin.last k) - lam i.castSucc) ^ 2 *
            ∑ j : Fin k, (lam i.castSucc - lam j.castSucc) * (a i j) ^ 2 =
          (∑ i : Fin k, ∑ j : Fin k,
            (lam (Fin.last k) - lam i.castSucc) * (lam (Fin.last k) - lam j.castSucc) *
              (lam i.castSucc - lam j.castSucc) * (a i j) ^ 2) -
          (∑ i : Fin k, ∑ j : Fin k,
            (lam (Fin.last k) - lam i.castSucc) * (lam j.castSucc - lam i.castSucc) ^ 2 *
              (a i j) ^ 2) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hdecomp, hzero_symm, zero_sub]
  have hcomplete_sq :
      0 ≤ ∑ i : Fin k, ∑ j : Fin k,
        (lam (Fin.last k) - lam i.castSucc) *
          ((lam j.castSucc - lam i.castSucc) * a i j + r i j) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (sub_nonneg.mpr (hlam_le i)) (sq_nonneg _)
  have hsq_id :
      2 * (∑ i : Fin k, ∑ j : Fin k,
          (lam (Fin.last k) - lam i.castSucc) * (lam j.castSucc - lam i.castSucc) *
            a i j * r i j) +
        (∑ i : Fin k, ∑ j : Fin k,
          (lam (Fin.last k) - lam i.castSucc) * (lam j.castSucc - lam i.castSucc) ^ 2 *
            (a i j) ^ 2) +
        (∑ i : Fin k, (lam (Fin.last k) - lam i.castSucc) * ∑ j : Fin k, (r i j) ^ 2) =
      ∑ i : Fin k, ∑ j : Fin k,
        (lam (Fin.last k) - lam i.castSucc) *
          ((lam j.castSucc - lam i.castSucc) * a i j + r i j) ^ 2 := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hmul2 :
      ∑ i : Fin k, (lam (Fin.last k) - lam i.castSucc) ^ 2 *
          (2 * ∫ x in sΩ, xp x * u i x * (-g i x) ∂dV) =
        2 * ∑ i : Fin k, (lam (Fin.last k) - lam i.castSucc) ^ 2 *
          ∫ x in sΩ, xp x * u i x * (-g i x) ∂dV := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hmul2_ar :
      ∑ i : Fin k, (lam (Fin.last k) - lam i.castSucc) ^ 2 *
          (2 * ∑ j : Fin k, a i j * r i j) =
        2 * ∑ i : Fin k, (lam (Fin.last k) - lam i.castSucc) ^ 2 *
          ∑ j : Fin k, a i j * r i j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hsub_r :
      ∑ i : Fin k, (lam (Fin.last k) - lam i.castSucc) *
          (∫ x in sΩ, (g i x) ^ 2 ∂dV - ∑ j : Fin k, (r i j) ^ 2) =
        (∑ i : Fin k, (lam (Fin.last k) - lam i.castSucc) * ∫ x in sΩ, (g i x) ^ 2 ∂dV) -
        (∑ i : Fin k, (lam (Fin.last k) - lam i.castSucc) * ∑ j : Fin k, (r i j) ^ 2) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  linarith

/-- **Coordinate-summed Proposition 1.1**: summing `(1.6)` over all `p : Fin n` yields the base
inequality specialized in Sections 4 and 5 (`arXiv:2412.15643`). -/
theorem proposition_1_1_sum {n : ℕ} {U : Opens (Eucl n)} {f : U → ℝ}
    (hf : ContMDiff 𝓘(ℝ, Eucl n) 𝓘(ℝ) ∞ f)
    (Ω : Opens (ConformalOpen hf))
    (hΩ_compact : IsCompact (closure (Ω : Set (ConformalOpen hf))))
    (hdiv : ∀ (v : ConformalOpen hf → ℝ)
        (X : (x : ConformalOpen hf) → TangentSpace 𝓘(ℝ, Eucl n) x),
      ContMDiff 𝓘(ℝ, Eucl n) 𝓘(ℝ) 1 v →
      Set.EqOn v 0 (frontier (Ω : Set (ConformalOpen hf))) →
      ContMDiff 𝓘(ℝ, Eucl n) (𝓘(ℝ, Eucl n)).tangent 1
        (fun x ↦ (⟨x, X x⟩ : TangentBundle 𝓘(ℝ, Eucl n) (ConformalOpen hf))) →
      ∫ x in (Ω : Set (ConformalOpen hf)),
          v x * TauCeti.Manifold.divergence 𝓘(ℝ, Eucl n) X x
          ∂TauCeti.riemannianVolume 𝓘(ℝ, Eucl n) (ConformalOpen hf) =
        -∫ x in (Ω : Set (ConformalOpen hf)), mvfderiv 𝓘(ℝ, Eucl n) v x (X x)
          ∂TauCeti.riemannianVolume 𝓘(ℝ, Eucl n) (ConformalOpen hf))
    {k : ℕ} (lam : Fin (k + 1) → ℝ)
    (hlam_le : ∀ i : Fin k, lam i.castSucc ≤ lam (Fin.last k))
    (u : Fin k → ConformalOpen hf → ℝ)
    (hu_smooth : ∀ i, ContMDiff 𝓘(ℝ, Eucl n) 𝓘(ℝ) 2 (u i))
    (hu_bdry : ∀ i, Set.EqOn (u i) 0 (frontier (Ω : Set (ConformalOpen hf))))
    (hu_eig : ∀ i, ∀ x ∈ (Ω : Set (ConformalOpen hf)),
      TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, Eucl n) (u i) x = -lam i.castSucc * u i x)
    (hu_ortho : ∀ i j,
      ∫ x in (Ω : Set (ConformalOpen hf)), u i x * u j x
        ∂TauCeti.riemannianVolume 𝓘(ℝ, Eucl n) (ConformalOpen hf) = if i = j then 1 else 0)
    (hrayleigh : ∀ v : ConformalOpen hf → ℝ,
      ContMDiff 𝓘(ℝ, Eucl n) 𝓘(ℝ) 2 v →
      Set.EqOn v 0 (frontier (Ω : Set (ConformalOpen hf))) →
      (∀ j : Fin k, ∫ x in (Ω : Set (ConformalOpen hf)), v x * u j x
        ∂TauCeti.riemannianVolume 𝓘(ℝ, Eucl n) (ConformalOpen hf) = 0) →
      lam (Fin.last k) * ∫ x in (Ω : Set (ConformalOpen hf)), v x ^ 2
          ∂TauCeti.riemannianVolume 𝓘(ℝ, Eucl n) (ConformalOpen hf) ≤
        ∫ x in (Ω : Set (ConformalOpen hf)),
          v x * (-TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, Eucl n) v x)
          ∂TauCeti.riemannianVolume 𝓘(ℝ, Eucl n) (ConformalOpen hf)) :
    ∑ i : Fin k, (lam (Fin.last k) - lam i.castSucc) ^ 2 *
        (∑ p : Fin n, ∫ x in (Ω : Set (ConformalOpen hf)),
          coordFun hf p x * u i x * (-coordGradTerm hf p (u i) x)
          ∂TauCeti.riemannianVolume 𝓘(ℝ, Eucl n) (ConformalOpen hf)) ≤
      ∑ i : Fin k, (lam (Fin.last k) - lam i.castSucc) *
        (∑ p : Fin n, ∫ x in (Ω : Set (ConformalOpen hf)), (coordGradTerm hf p (u i) x) ^ 2
          ∂TauCeti.riemannianVolume 𝓘(ℝ, Eucl n) (ConformalOpen hf)) := by
  have hsum := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) ↦
    proposition_1_1 hf Ω hΩ_compact hdiv lam hlam_le u hu_smooth hu_bdry hu_eig hu_ortho hrayleigh p
  rw [Finset.sum_comm] at hsum
  conv_rhs at hsum => rw [Finset.sum_comm]
  simpa only [Finset.mul_sum] using hsum

end Proposition1_1

end Papers.arxiv_2412_15643
