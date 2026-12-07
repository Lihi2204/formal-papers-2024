module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Bryukhov, "Potential Vector Fields
   in $\mathbb R^3$ and $\alpha$-Meridional Mappings of the Second Kind $(\alpha \in \mathbb R)$",
   arXiv:2412.19536v2, https://arxiv.org/abs/2412.19536. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_19536.PreliminariesGradient

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Meridional Mappings and 3D Gradient Systems

This module formalizes Section 4 of Dmitry Bryukhov, *"Potential Vector Fields in $\mathbb{R}^3$
and $\alpha$-Meridional Mappings of the Second Kind $(\alpha \in \mathbb{R})$"*
(`arXiv:2412.19536v2`, `Bryukhov-arXiv-15Sep26-3D.tex` lines 1184–1571; Theorem 6
(`Bryukhov-arXiv-15Sep26-3D.tex:1406-1432`) on the structure of equilibria is formalized in
`MeridionalEquilibria`), under standard Lean axioms.

## Main declarations

* `IsAxisymmetricGradientSystemOn`, `isAxisymmetricGradientSystemOn_iff`,
  `IsAxisymmetricGradientSystemOn.meridional_velocity`,
  `isContinuityPotentialOn_of_jacobiMultiplier`, `isWeightedPotentialFieldOn_iff_jacobiMultiplier`,
  `isWeightedPotentialFieldOn_iff_jacobiMultiplier_of_gradient`: smooth axisymmetric gradient
  systems (Definition 21) and the Jacobi-multiplier / continuity-equation equivalences
  (`multiplier-3`, `Liouville-3-Poincare`, Remark 10).
* `IsGradientPathlineOn`, `IsStreamlineCurveOn`, `streamline_reduced_dx0`,
  `streamline_reduced_dx1`, `exists_streamline_reduced_dx0_local`,
  `exists_streamline_reduced_dx1_local`, `nullclineOn`,
  `iInter_nullclineOn_eq_equilibriaSetOn`: parameterized gradient pathline equations, Acheson
  streamline system, reduced coordinate ODEs (both chain-rule and local inverse-function-theorem
  existence forms), $x_l$-nullclines (Definition 22), and the unconditional intersection identity
  for equilibria.
* `IsVekuaMeridionalPairOn`, `IsMeridionalVelocityPairOn`, `meridionalField3`,
  `meridionalJacobianMatrix`, `meridionalEig0`, `meridionalEig1`, `meridionalEig2`,
  `meridionalJacobianMatrix_charpoly`, `meridionalJacobianMatrix_charpoly_roots`,
  `meridionalJacobianMatrix_det_eq_zero_iff`, `meridionalJacobianMatrix_zero_invariants`,
  `meridionalJacobianMatrix_zero_invariantIII_lt_zero_iff`, `meridionalField3_zero_invariants`:
  Vekua-type meridional systems, 3D lifted meridional fields, explicit $3 \times 3$ meridional
  Jacobian, characteristic polynomial factorization (Theorem 5), discriminant nonnegativity
  (Remark 11), degenerate-point criterion, and $\alpha = 0$ principal invariants with the
  $III_{\mathbf{J}(\vec V)} < 0$ sign characterization.
* `IsAlphaMeridionalFirstKind`, `IsAlphaMeridionalSecondKind`, `IsHarmonicMeridionalFirstKind`,
  `IsHarmonicMeridionalSecondKind`, `IsAlphaMeridionalFuncFirstKind`,
  `IsAlphaMeridionalFuncSecondKind`, `isAlphaMeridionalFuncSecondKind_iff_firstKind_star`,
  `isAlphaMeridionalFuncFirstKind_reducedQuat_iff`,
  `isAlphaMeridionalFuncSecondKind_reducedQuat_iff`,
  `exists_isAlphaMeridionalFuncFirstKind_and_secondKind`, `contDiffOn_meridionalField3`,
  `isAlphaMeridionalSecondKind_meridionalField3`,
  `isHarmonicMeridionalSecondKind_of_harmonic_potential`,
  `exists_harmonic_potential_of_isHarmonicMeridionalSecondKind`,
  `exists_potential_of_isAlphaMeridionalSecondKind`,
  `zeroSet_isAlphaMeridionalFuncSecondKind_eq`: 3D $\alpha$-meridional and harmonic meridional
  mappings and functions of the first and second kind (with $C^1$ regularity, including
  $\alpha = 0$), global potential existence, non-vacuity witnesses, and zero-set coincidences.

## Source correspondence

* Section 4 (`sec4`, lines 1184–1571): Definition 21 (`IsAxisymmetricGradientSystemOn`; line 1195
  prints $\mathbb{R}^4 = \{(x_0, x_1, x_2)\}$ for $\mathbb{R}^3$), eqns `multiplier-3` and
  `Liouville-3-Poincare`, Remark 10, eqns `traject`, `streamline-Acheson`, reduced streamline ODEs,
  Definition 22 (`nullclineOn`), eqns `A_3^alpha system-meridional`, `Bryukhov-vector-meridional`,
  `VG tensor-merid`, `characteristic lambda-alpha`, Theorem 5 (`Roots-alpha`, line 1371), Remark
  11, eqn `degenerate-alpha`, Definitions 24–25, Remark 12, eqns `VG tensor-merid-0` (note line
  1504 prints $E_\rho$ for $V_\rho$), $\alpha = 0$ principal invariants and sign condition
  $III_{\mathbf{J}(\vec V)} < 0$ (lines 1515–1539), and `characteristic-0`.
-/

public section
noncomputable section

open Laplacian Matrix Polynomial Set
open scoped Gradient Quaternion RealInnerProductSpace Topology

namespace Papers.arxiv_2412_19536

private def coordCLM {n : ℕ} (i : Fin n) : SpaceN n →L[ℝ] ℝ := EuclideanSpace.proj i

private def coord3CLM (i : Fin 3) : Vec3 →L[ℝ] ℝ := coordCLM i

private theorem coord_hasDerivAt_of_vec3 {γ : ℝ → Vec3} {v : Vec3} {t : ℝ}
    (hγ : HasDerivAt γ v t) (l : Fin 3) : HasDerivAt (fun τ ↦ γ τ l) (v l) t :=
  (coord3CLM l).hasFDerivAt.comp_hasDerivAt t hγ

private def vec3BasisCLM : (Fin 3 → ℝ) →L[ℝ] Vec3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun c ↦ vec3 (c 0) (c 1) (c 2)
      map_add' := fun a b ↦ by apply ext_vec3 <;> simp
      map_smul' := fun r a ↦ by apply ext_vec3 <;> simp }

private def conj3CLM : Vec3 →L[ℝ] Vec3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ vec3 (v 0) (-v 1) (-v 2)
      map_add' := fun a b ↦ by apply ext_vec3 <;> simp <;> ring
      map_smul' := fun r a ↦ by apply ext_vec3 <;> simp }

private theorem contDiffOn_conjField3_iff {n : WithTop ℕ∞} {V : Vec3 → Vec3} {Λ : Set Vec3} :
    ContDiffOn ℝ n (conjField3 V) Λ ↔ ContDiffOn ℝ n V Λ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' : ContDiffOn ℝ n (fun x ↦ conj3CLM (conjField3 V x)) Λ :=
      conj3CLM.contDiff.comp_contDiffOn h
    have hfn : (fun x ↦ conj3CLM (conjField3 V x)) = V := by
      funext x; apply ext_vec3 <;> simp [conj3CLM]
    rwa [hfn] at h'
  · exact (conj3CLM.contDiff.comp_contDiffOn h).congr fun _ _ ↦ rfl

private def vec3TripleCLM : (ℝ × ℝ × ℝ) →L[ℝ] Vec3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun t ↦ vec3 t.1 t.2.1 t.2.2
      map_add' := fun a b ↦ by apply ext_vec3 <;> simp
      map_smul' := fun r a ↦ by apply ext_vec3 <;> simp }

private theorem contDiffAt_vec3 {n : WithTop ℕ∞} {f₀ f₁ f₂ : Vec3 → ℝ} {x : Vec3}
    (h₀ : ContDiffAt ℝ n f₀ x) (h₁ : ContDiffAt ℝ n f₁ x) (h₂ : ContDiffAt ℝ n f₂ x) :
    ContDiffAt ℝ n (fun y ↦ vec3 (f₀ y) (f₁ y) (f₂ y)) x :=
  (vec3TripleCLM.contDiff.contDiffAt.comp x (h₀.prodMk (h₁.prodMk h₂))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl)

/-! ### 1. Axisymmetric Gradient Systems, Jacobi Multipliers, Pathlines, and Nullclines -/

/-- Smooth axisymmetric gradient system $\dot{x} = \vec{V}(x) = \nabla h(x)$ with $C^2$
meridional velocity potential $h$ (`x₂ ∂₁ h = x₁ ∂₂ h`) on a simply connected open domain
$\Lambda \subset \mathbb{R}^3$ (Definition 21, `Bryukhov-arXiv-15Sep26-3D.tex:1193-1204`; line
1195 prints $\mathbb{R}^4 = \{(x_0, x_1, x_2)\}$ for $\mathbb{R}^3$). -/
def IsAxisymmetricGradientSystemOn (V : Vec3 → Vec3) (h : Vec3 → ℝ) (Λ : Set Vec3) : Prop :=
  IsSmoothGradientSystemOn V h Λ ∧ IsMeridionalPotentialOn h Λ

/-- Unfolding characterization of `IsAxisymmetricGradientSystemOn`. -/
theorem isAxisymmetricGradientSystemOn_iff (V : Vec3 → Vec3) (h : Vec3 → ℝ) (Λ : Set Vec3) :
    IsAxisymmetricGradientSystemOn V h Λ ↔
      IsOpen Λ ∧ IsSimplyConnected Λ ∧ ContDiffOn ℝ 2 h Λ ∧
        (∀ x ∈ Λ, V x = gradient h x) ∧ IsMeridionalPotentialOn h Λ := by
  exact ⟨fun ⟨⟨h1, h2, h3, h4⟩, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨⟨h1, h2, h3, h4⟩, h5⟩⟩

/-- Every smooth axisymmetric gradient system satisfies $x_2 V_1 = x_1 V_2$ on $\Lambda$. -/
theorem IsAxisymmetricGradientSystemOn.meridional_velocity {V : Vec3 → Vec3} {h : Vec3 → ℝ}
    {Λ : Set Vec3} (hsys : IsAxisymmetricGradientSystemOn V h Λ) :
    ∀ x ∈ Λ, x 2 * V x 1 = x 1 * V x 2 := fun x hx ↦ by
  have hm := hsys.2 x hx
  rw [← gradient_apply_eq_partialDeriv, ← gradient_apply_eq_partialDeriv,
    ← hsys.1.2.2.2 x hx] at hm
  exact sub_eq_zero.mp hm

/-- Divergence-form continuity equation for a gradient system with Jacobi multiplier $M$
(`Liouville-3-Poincare`, `Bryukhov-arXiv-15Sep26-3D.tex:1231-1236`): if $M$ is a Jacobi
multiplier for a smooth gradient system $\vec{V} = \nabla h$ on $\Lambda$, then $h$ satisfies
$\mathrm{div}(M \nabla h) = 0$ on $\Lambda$. -/
theorem isContinuityPotentialOn_of_jacobiMultiplier {M h : Vec3 → ℝ} {V : Vec3 → Vec3}
    {Λ : Set Vec3} (hgrad : IsSmoothGradientSystemOn V h Λ)
    (hM : IsJacobiMultiplierOn M V Λ) : IsContinuityPotentialOn M h Λ := fun x hx ↦ by
  have hdiv : div3 (fun y ↦ M y • gradient h y) x = div3 (fun y ↦ M y • V y) x := by
    simp only [div3_def, PiLp.smul_apply, smul_eq_mul]
    have hp : ∀ i : Fin 3, partialDeriv i (fun y ↦ M y * gradient h y i) x =
        partialDeriv i (fun y ↦ M y * V y i) x := fun i ↦
      partialDeriv_congr_nhds i <| Filter.Eventually.mono (hgrad.1.mem_nhds hx) fun y hy ↦ by
        dsimp only; rw [hgrad.2.2.2 y hy]
    rw [hp 0, hp 1, hp 2]
  exact hdiv.trans (hM.2.2 x hx)

/-- Equivalence between weighted potential fields and irrotational fields admitting a Jacobi
multiplier $M > 0$ (`Bryukhov-arXiv-15Sep26-3D.tex:1212-1241`, Remark 10). -/
theorem isWeightedPotentialFieldOn_iff_jacobiMultiplier {M : Vec3 → ℝ} {V : Vec3 → Vec3}
    {Λ : Set Vec3} (hM_cd : ContDiffOn ℝ 1 M Λ) (hM_pos : ∀ x ∈ Λ, 0 < M x) :
    IsWeightedPotentialFieldOn M V Λ ↔
      IsJacobiMultiplierOn M V Λ ∧ ∀ x ∈ Λ, curl3 V x = 0 :=
  ⟨fun hW ↦ ⟨hW.isJacobiMultiplierOn hM_cd hM_pos, fun x hx ↦ (hW x hx).2⟩,
    fun ⟨hM, hcurl⟩ x hx ↦ ⟨hM.2.2 x hx, hcurl x hx⟩⟩

/-- For a smooth gradient system $\vec{V} = \nabla h$ with $C^1$ positive weight/multiplier $M$
on $\Lambda$, Remark 10 (`Bryukhov-arXiv-15Sep26-3D.tex:1238-1241`) gives exact equivalence of
the weighted potential system, Jacobi multiplier property, and continuity equation
$\mathrm{div}(M \nabla h) = 0$. -/
theorem isWeightedPotentialFieldOn_iff_jacobiMultiplier_of_gradient {M h : Vec3 → ℝ}
    {V : Vec3 → Vec3} {Λ : Set Vec3} (hgrad : IsSmoothGradientSystemOn V h Λ)
    (hM_cd : ContDiffOn ℝ 1 M Λ) (hM_pos : ∀ x ∈ Λ, 0 < M x) :
    (IsWeightedPotentialFieldOn M V Λ ↔ IsJacobiMultiplierOn M V Λ) ∧
      (IsJacobiMultiplierOn M V Λ ↔ IsContinuityPotentialOn M h Λ) := by
  have hcurl : ∀ x ∈ Λ, curl3 V x = 0 := fun x hx ↦ by
    have hp : ∀ i j : Fin 3,
        partialDeriv i (fun y ↦ V y j) x = partialDeriv i (fun y ↦ gradient h y j) x :=
      fun i j ↦ partialDeriv_congr_nhds i <|
        Filter.Eventually.mono (hgrad.1.mem_nhds hx) fun y hy ↦
          congr_arg (fun v : Vec3 ↦ v j) (hgrad.2.2.2 y hy)
    rw [curl3_def, hp 1 2, hp 2 1, hp 2 0, hp 0 2, hp 0 1, hp 1 0, ← curl3_def]
    exact curl3_gradient_eq_zero (hgrad.2.2.1.contDiffAt (hgrad.1.mem_nhds hx))
  refine ⟨?_, ⟨isContinuityPotentialOn_of_jacobiMultiplier hgrad, fun hcont ↦ ?_⟩⟩
  · rw [isWeightedPotentialFieldOn_iff_jacobiMultiplier hM_cd hM_pos]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hcurl⟩⟩
  · refine ⟨hM_cd, hM_pos, fun x hx ↦ ?_⟩
    have hdiv : div3 (fun y ↦ M y • V y) x = div3 (fun y ↦ M y • gradient h y) x := by
      simp only [div3_def, PiLp.smul_apply, smul_eq_mul]
      have hp : ∀ i : Fin 3, partialDeriv i (fun y ↦ M y * V y i) x =
          partialDeriv i (fun y ↦ M y * gradient h y i) x := fun i ↦
        partialDeriv_congr_nhds i <| Filter.Eventually.mono (hgrad.1.mem_nhds hx) fun y hy ↦ by
          dsimp only; rw [hgrad.2.2.2 y hy]
      rw [hp 0, hp 1, hp 2]
    exact hdiv.trans (hcont x hx)

/-- Parameterized gradient pathline curve `dx_l / dt = ∂h/∂x_l(γ(t); μ)` on `I ⊆ ℝ`. -/
def IsGradientPathlineOn (h : ℝ → Vec3 → ℝ) (μ : ℝ) (γ : ℝ → Vec3) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, ∀ l : Fin 3, HasDerivAt (fun τ ↦ γ τ l) (partialDeriv l (h μ) (γ t)) t

/-- Coordinate pathline derivatives hold iff `dγ/dt = ∇h(γ(t); μ)` along `I`. -/
theorem isGradientPathlineOn_iff_hasDerivAt_gradient (h : ℝ → Vec3 → ℝ) (μ : ℝ)
    (γ : ℝ → Vec3) (I : Set ℝ) :
    IsGradientPathlineOn h μ γ I ↔ ∀ t ∈ I, HasDerivAt γ (gradient (h μ) (γ t)) t := by
  refine forall₂_congr fun t _ ↦ ?_
  constructor
  · intro hcoord
    have hcomp : HasDerivAt (fun τ ↦ fun l : Fin 3 ↦ γ τ l)
        (fun l : Fin 3 ↦ partialDeriv l (h μ) (γ t)) t := by
      rw [hasDerivAt_iff_hasFDerivAt]
      exact hasFDerivAt_pi.2 fun l ↦ (hcoord l).hasFDerivAt
    have hsum := vec3BasisCLM.hasFDerivAt.comp_hasDerivAt t hcomp
    have hfn : (vec3BasisCLM ∘ fun τ l ↦ γ τ l) = γ := by
      funext τ; apply ext_vec3 <;> rfl
    have hval : vec3BasisCLM (fun l : Fin 3 ↦ partialDeriv l (h μ) (γ t)) =
        gradient (h μ) (γ t) := by
      apply ext_vec3 <;> simp [vec3BasisCLM]
    rwa [hfn, hval] at hsum
  · intro hγ l
    have hc := coord_hasDerivAt_of_vec3 hγ l
    rwa [gradient_apply_eq_partialDeriv] at hc

/-- Streamline equations `(dx₀/ds)/V₀ = (dx₁/ds)/V₁ = (dx₂/ds)/V₂` along a differentiable curve
`γ` on `I`. -/
def IsStreamlineCurveOn (V : Vec3 → Vec3) (γ : ℝ → Vec3) (I : Set ℝ) : Prop :=
  (∀ s ∈ I, DifferentiableAt ℝ γ s) ∧
    (∀ s ∈ I, ∀ l : Fin 3, V (γ s) l ≠ 0) ∧
    ∀ s ∈ I,
      deriv (fun τ ↦ γ τ 0) s / V (γ s) 0 = deriv (fun τ ↦ γ τ 1) s / V (γ s) 1 ∧
        deriv (fun τ ↦ γ τ 1) s / V (γ s) 1 = deriv (fun τ ↦ γ τ 2) s / V (γ s) 2

/-- Unfolding lemma for `IsStreamlineCurveOn`. -/
theorem isStreamlineCurveOn_def (V : Vec3 → Vec3) (γ : ℝ → Vec3) (I : Set ℝ) :
    IsStreamlineCurveOn V γ I ↔
      (∀ s ∈ I, DifferentiableAt ℝ γ s) ∧
        (∀ s ∈ I, ∀ l : Fin 3, V (γ s) l ≠ 0) ∧
        ∀ s ∈ I,
          deriv (fun τ ↦ γ τ 0) s / V (γ s) 0 = deriv (fun τ ↦ γ τ 1) s / V (γ s) 1 ∧
            deriv (fun τ ↦ γ τ 1) s / V (γ s) 1 = deriv (fun τ ↦ γ τ 2) s / V (γ s) 2 := by
  exact Iff.rfl

/-- Every steady integral curve `γ' = V ∘ γ` with nonvanishing velocity components satisfies the
streamline equations on `I`. -/
theorem isStreamlineCurveOn_of_integralCurve {V : Vec3 → Vec3} {γ : ℝ → Vec3} {I : Set ℝ}
    (hγ : ∀ s ∈ I, HasDerivAt γ (V (γ s)) s)
    (hV : ∀ s ∈ I, ∀ l : Fin 3, V (γ s) l ≠ 0) :
    IsStreamlineCurveOn V γ I := by
  refine ⟨fun s hs ↦ (hγ s hs).differentiableAt, hV, fun s hs ↦ ?_⟩
  have d0 := (coord_hasDerivAt_of_vec3 (hγ s hs) 0).deriv
  have d1 := (coord_hasDerivAt_of_vec3 (hγ s hs) 1).deriv
  have d2 := (coord_hasDerivAt_of_vec3 (hγ s hs) 2).deriv
  rw [d0, d1, d2, div_self (hV s hs 0), div_self (hV s hs 1), div_self (hV s hs 2)]
  exact ⟨rfl, rfl⟩

/-- Reduced streamline ODEs `dx₁/dx₀ = V₁/V₀` and `dx₂/dx₀ = V₂/V₀` when `V₀ ≠ 0`. -/
theorem streamline_reduced_dx0 {V : ℝ → Vec3 → Vec3} {μ : ℝ} {γ : ℝ → Vec3} {I : Set ℝ}
    {x₁ x₂ : ℝ → ℝ} (hI : IsOpen I) (hγ : ∀ t ∈ I, HasDerivAt γ (V μ (γ t)) t)
    (hV0 : ∀ t ∈ I, V μ (γ t) 0 ≠ 0)
    (hx₁ : ∀ t ∈ I, x₁ (γ t 0) = γ t 1) (hx₂ : ∀ t ∈ I, x₂ (γ t 0) = γ t 2)
    (hx₁_diff : ∀ t ∈ I, DifferentiableAt ℝ x₁ (γ t 0))
    (hx₂_diff : ∀ t ∈ I, DifferentiableAt ℝ x₂ (γ t 0)) :
    ∀ t ∈ I, deriv x₁ (γ t 0) = V μ (γ t) 1 / V μ (γ t) 0 ∧
      deriv x₂ (γ t 0) = V μ (γ t) 2 / V μ (γ t) 0 := fun t ht ↦ by
  have d0 := coord_hasDerivAt_of_vec3 (hγ t ht) 0
  have hc1 := ((hx₁_diff t ht).hasDerivAt.comp t d0).congr_of_eventuallyEq
    (Filter.Eventually.mono (hI.mem_nhds ht) fun s hs ↦ (hx₁ s hs).symm)
  have hc2 := ((hx₂_diff t ht).hasDerivAt.comp t d0).congr_of_eventuallyEq
    (Filter.Eventually.mono (hI.mem_nhds ht) fun s hs ↦ (hx₂ s hs).symm)
  exact ⟨(eq_div_iff (hV0 t ht)).mpr (hc1.unique (coord_hasDerivAt_of_vec3 (hγ t ht) 1)),
    (eq_div_iff (hV0 t ht)).mpr (hc2.unique (coord_hasDerivAt_of_vec3 (hγ t ht) 2))⟩

/-- Reduced streamline ODEs `dx₀/dx₁ = V₀/V₁` and `dx₂/dx₁ = V₂/V₁` when `V₁ ≠ 0`. -/
theorem streamline_reduced_dx1 {V : ℝ → Vec3 → Vec3} {μ : ℝ} {γ : ℝ → Vec3} {I : Set ℝ}
    {x₀ x₂ : ℝ → ℝ} (hI : IsOpen I) (hγ : ∀ t ∈ I, HasDerivAt γ (V μ (γ t)) t)
    (hV1 : ∀ t ∈ I, V μ (γ t) 1 ≠ 0)
    (hx₀ : ∀ t ∈ I, x₀ (γ t 1) = γ t 0) (hx₂ : ∀ t ∈ I, x₂ (γ t 1) = γ t 2)
    (hx₀_diff : ∀ t ∈ I, DifferentiableAt ℝ x₀ (γ t 1))
    (hx₂_diff : ∀ t ∈ I, DifferentiableAt ℝ x₂ (γ t 1)) :
    ∀ t ∈ I, deriv x₀ (γ t 1) = V μ (γ t) 0 / V μ (γ t) 1 ∧
      deriv x₂ (γ t 1) = V μ (γ t) 2 / V μ (γ t) 1 := fun t ht ↦ by
  have d1 := coord_hasDerivAt_of_vec3 (hγ t ht) 1
  have hc0 := ((hx₀_diff t ht).hasDerivAt.comp t d1).congr_of_eventuallyEq
    (Filter.Eventually.mono (hI.mem_nhds ht) fun s hs ↦ (hx₀ s hs).symm)
  have hc2 := ((hx₂_diff t ht).hasDerivAt.comp t d1).congr_of_eventuallyEq
    (Filter.Eventually.mono (hI.mem_nhds ht) fun s hs ↦ (hx₂ s hs).symm)
  exact ⟨(eq_div_iff (hV1 t ht)).mpr (hc0.unique (coord_hasDerivAt_of_vec3 (hγ t ht) 0)),
    (eq_div_iff (hV1 t ht)).mpr (hc2.unique (coord_hasDerivAt_of_vec3 (hγ t ht) 2))⟩

private theorem contDiffOn_one_of_hasDerivAt_continuousOn {f f' : ℝ → ℝ} {U : Set ℝ}
    (hU : IsOpen U) (hf : ∀ x ∈ U, HasDerivAt f (f' x) x) (hf' : ContinuousOn f' U) :
    ContDiffOn ℝ 1 f U := by
  rw [show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 by norm_num,
    contDiffOn_succ_iff_hasFDerivWithinAt (by simp)]
  intro x hx
  refine ⟨U, mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hx), fun h ↦ False.elim (by simp at h),
    fun y ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (f' y),
    fun y hy ↦ (hf y hy).hasFDerivAt.hasFDerivWithinAt, ?_⟩
  rw [contDiffOn_zero]
  exact (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).continuous.comp_continuousOn hf'

private theorem streamline_local_coord_inv {V : ℝ → Vec3 → Vec3} {μ : ℝ} {γ : ℝ → Vec3}
    {I : Set ℝ} {t₀ : ℝ} (k : Fin 3) (hI : IsOpen I) (ht₀ : t₀ ∈ I)
    (hγ : ∀ t ∈ I, HasDerivAt γ (V μ (γ t)) t)
    (hV_cont : ContinuousOn (fun t ↦ V μ (γ t)) I) (hVk : V μ (γ t₀) k ≠ 0) :
    ∃ (U J : Set ℝ) (τ : ℝ → ℝ),
      IsOpen U ∧ γ t₀ k ∈ U ∧ IsOpen J ∧ t₀ ∈ J ∧ J ⊆ I ∧
      (∀ t ∈ J, γ t k ∈ U ∧ τ (γ t k) = t) ∧
      (∀ x ∈ U, τ x ∈ J ∧ γ (τ x) k = x ∧ V μ (γ (τ x)) k ≠ 0) ∧
      HasStrictDerivAt τ (V μ (γ t₀) k)⁻¹ (γ t₀ k) ∧
      (∀ l : Fin 3,
        ContDiffOn ℝ 1 (fun x ↦ γ (τ x) l) U ∧
        ∀ x ∈ U, HasDerivAt (fun y ↦ γ (τ y) l) (V μ (γ (τ x)) l / V μ (γ (τ x)) k) x) := by
  let g : ℝ → ℝ := fun t ↦ γ t k
  have hg_deriv : ∀ t ∈ I, HasDerivAt g (V μ (γ t) k) t := fun t ht ↦
    coord_hasDerivAt_of_vec3 (hγ t ht) k
  have hVk_cont : ContinuousOn (fun t ↦ V μ (γ t) k) I :=
    (coord3CLM k).continuous.comp_continuousOn hV_cont
  have hg₀ : HasStrictDerivAt g (V μ (γ t₀) k) t₀ :=
    hasStrictDerivAt_of_hasDerivAt_of_continuousAt
      (Filter.Eventually.mono (hI.mem_nhds ht₀) fun t ht ↦ hg_deriv t ht)
      (hVk_cont.continuousAt (hI.mem_nhds ht₀))
  let e := (hg₀.hasStrictFDerivAt_equiv hVk).toOpenPartialHomeomorph g
  let τ : ℝ → ℝ := hg₀.localInverse g (V μ (γ t₀) k) t₀ hVk
  have hτ_strict : HasStrictDerivAt τ (V μ (γ t₀) k)⁻¹ (g t₀) := hg₀.to_localInverse hVk
  have ht₀_src : t₀ ∈ e.source :=
    (hg₀.hasStrictFDerivAt_equiv hVk).mem_toOpenPartialHomeomorph_source
  let J : Set ℝ := e.source ∩ (I ∩ (fun t ↦ V μ (γ t) k) ⁻¹' {0}ᶜ)
  have hJ_open : IsOpen J :=
    e.open_source.inter (hVk_cont.isOpen_inter_preimage hI isOpen_compl_singleton)
  have ht₀_J : t₀ ∈ J := ⟨ht₀_src, ht₀, hVk⟩
  let U : Set ℝ := e.target ∩ e.symm ⁻¹' J
  have hU_open : IsOpen U := e.continuousOn_symm.isOpen_inter_preimage e.open_target hJ_open
  have hg₀_U : g t₀ ∈ U := by
    refine ⟨e.map_source ht₀_src, ?_⟩
    change e.symm (e t₀) ∈ J
    rw [e.left_inv ht₀_src]
    exact ht₀_J
  have hJ_maps : ∀ t ∈ J, g t ∈ U ∧ τ (g t) = t := fun t ht ↦ by
    have hinv : τ (g t) = t := by
      change e.symm (e t) = t
      exact e.left_inv ht.1
    exact ⟨⟨e.map_source ht.1, by change e.symm (e t) ∈ J; rw [e.left_inv ht.1]; exact ht⟩, hinv⟩
  have hU_maps : ∀ x ∈ U, τ x ∈ J ∧ g (τ x) = x ∧ V μ (γ (τ x)) k ≠ 0 := fun x hx ↦
    ⟨hx.2, e.right_inv hx.1, hx.2.2.2⟩
  have hτ_deriv : ∀ x ∈ U, HasDerivAt τ (V μ (γ (τ x)) k)⁻¹ x := fun x hx ↦
    HasDerivAt.of_local_left_inverse (e.symm.continuousAt hx.1)
      (hg_deriv (τ x) hx.2.2.1) hx.2.2.2 (e.eventually_right_inverse hx.1)
  have hτ_cont : ContinuousOn τ U := e.continuousOn_symm.mono fun _ hx ↦ hx.1
  have hV_comp_cont : ContinuousOn (fun x ↦ V μ (γ (τ x))) U :=
    hV_cont.comp hτ_cont fun _ hx ↦ hx.2.2.1
  refine ⟨U, J, τ, hU_open, hg₀_U, hJ_open, ht₀_J, fun _ ht ↦ ht.2.1, hJ_maps, hU_maps,
    hτ_strict, fun l ↦ ?_⟩
  have hcomp_deriv : ∀ x ∈ U,
      HasDerivAt (fun y ↦ γ (τ y) l) (V μ (γ (τ x)) l / V μ (γ (τ x)) k) x := fun x hx ↦ by
    have hd := (coord_hasDerivAt_of_vec3 (hγ (τ x) hx.2.2.1) l).comp x (hτ_deriv x hx)
    simpa only [Function.comp_def, div_eq_mul_inv] using hd
  have hd_cont : ContinuousOn (fun x ↦ V μ (γ (τ x)) l / V μ (γ (τ x)) k) U :=
    ((coord3CLM l).continuous.comp_continuousOn hV_comp_cont).div
      ((coord3CLM k).continuous.comp_continuousOn hV_comp_cont) fun x hx ↦ hx.2.2.2
  exact ⟨contDiffOn_one_of_hasDerivAt_continuousOn hU_open hcomp_deriv hd_cont, hcomp_deriv⟩

/-- Local inverse-function-theorem existence for the reduced streamline ODEs in `x₀`: whenever
`γ' = V(γ; μ)` is `C¹` on an open set `I` with `V₀(γ(t₀); μ) ≠ 0`, there exist an open
neighborhood `U` of `γ(t₀) 0`, an open neighborhood `J ⊆ I` of `t₀`, and `C¹` functions
`x₁, x₂ : ℝ → ℝ` on `U` parameterizing `γ` on `J` (`x₁(γ(t) 0) = γ(t) 1`, `x₂(γ(t) 0) = γ(t) 2`)
and satisfying `dx₁/dx₀ = V₁/V₀` and `dx₂/dx₀ = V₂/V₀` on `U` (without extra function or
differentiability binders). -/
theorem exists_streamline_reduced_dx0_local {V : ℝ → Vec3 → Vec3} {μ : ℝ} {γ : ℝ → Vec3}
    {I : Set ℝ} {t₀ : ℝ} (hI : IsOpen I) (ht₀ : t₀ ∈ I)
    (hγ : ∀ t ∈ I, HasDerivAt γ (V μ (γ t)) t)
    (hV_cont : ContinuousOn (fun t ↦ V μ (γ t)) I) (hV0 : V μ (γ t₀) 0 ≠ 0) :
    ∃ (U J : Set ℝ) (x₁ x₂ : ℝ → ℝ),
      IsOpen U ∧ γ t₀ 0 ∈ U ∧ IsOpen J ∧ t₀ ∈ J ∧ J ⊆ I ∧
      (∀ t ∈ J, γ t 0 ∈ U ∧ x₁ (γ t 0) = γ t 1 ∧ x₂ (γ t 0) = γ t 2) ∧
      (∀ x₀ ∈ U, V μ (vec3 x₀ (x₁ x₀) (x₂ x₀)) 0 ≠ 0) ∧
      ContDiffOn ℝ 1 x₁ U ∧ ContDiffOn ℝ 1 x₂ U ∧
      (∀ t ∈ J, deriv x₁ (γ t 0) = V μ (γ t) 1 / V μ (γ t) 0 ∧
        deriv x₂ (γ t 0) = V μ (γ t) 2 / V μ (γ t) 0) ∧
      (∀ x₀ ∈ U,
        HasDerivAt x₁
          (V μ (vec3 x₀ (x₁ x₀) (x₂ x₀)) 1 / V μ (vec3 x₀ (x₁ x₀) (x₂ x₀)) 0) x₀ ∧
        HasDerivAt x₂
          (V μ (vec3 x₀ (x₁ x₀) (x₂ x₀)) 2 / V μ (vec3 x₀ (x₁ x₀) (x₂ x₀)) 0) x₀) := by
  obtain ⟨U, J, τ, hU_open, hx₀_U, hJ_open, ht₀_J, hJ_I, hJ_maps, hU_maps, _, hcoords⟩ :=
    streamline_local_coord_inv 0 hI ht₀ hγ hV_cont hV0
  let x₁ : ℝ → ℝ := fun x₀ ↦ γ (τ x₀) 1
  let x₂ : ℝ → ℝ := fun x₀ ↦ γ (τ x₀) 2
  have hvec : ∀ x₀ ∈ U, γ (τ x₀) = vec3 x₀ (x₁ x₀) (x₂ x₀) := fun x₀ hx₀ ↦ by
    apply ext_vec3 <;> simp [x₁, x₂, (hU_maps x₀ hx₀).2.1]
  obtain ⟨hx₁_cd, hx₁_d⟩ := hcoords 1
  obtain ⟨hx₂_cd, hx₂_d⟩ := hcoords 2
  have hJ_graph : ∀ t ∈ J, γ t 0 ∈ U ∧ x₁ (γ t 0) = γ t 1 ∧ x₂ (γ t 0) = γ t 2 :=
    fun t ht ↦ ⟨(hJ_maps t ht).1, by simp [x₁, (hJ_maps t ht).2],
      by simp [x₂, (hJ_maps t ht).2]⟩
  have hV0_J : ∀ t ∈ J, V μ (γ t) 0 ≠ 0 := fun t ht ↦ by
    have hne := (hU_maps (γ t 0) (hJ_maps t ht).1).2.2
    rwa [(hJ_maps t ht).2] at hne
  have hred := streamline_reduced_dx0 hJ_open (fun t ht ↦ hγ t (hJ_I ht)) hV0_J
    (fun t ht ↦ (hJ_graph t ht).2.1) (fun t ht ↦ (hJ_graph t ht).2.2)
    (fun t ht ↦ (hx₁_d (γ t 0) (hJ_maps t ht).1).differentiableAt)
    (fun t ht ↦ (hx₂_d (γ t 0) (hJ_maps t ht).1).differentiableAt)
  refine ⟨U, J, x₁, x₂, hU_open, hx₀_U, hJ_open, ht₀_J, hJ_I, hJ_graph,
    fun x₀ hx₀ ↦ by rw [← hvec x₀ hx₀]; exact (hU_maps x₀ hx₀).2.2,
    hx₁_cd, hx₂_cd, hred, fun x₀ hx₀ ↦ ⟨?_, ?_⟩⟩
  · have h := hx₁_d x₀ hx₀; rwa [hvec x₀ hx₀] at h
  · have h := hx₂_d x₀ hx₀; rwa [hvec x₀ hx₀] at h

/-- Local inverse-function-theorem existence for the reduced streamline ODEs in `x₁`: whenever
`γ' = V(γ; μ)` is `C¹` on an open set `I` with `V₁(γ(t₀); μ) ≠ 0`, there exist an open
neighborhood `U` of `γ(t₀) 1`, an open neighborhood `J ⊆ I` of `t₀`, and `C¹` functions
`x₀, x₂ : ℝ → ℝ` on `U` parameterizing `γ` on `J` (`x₀(γ(t) 1) = γ(t) 0`, `x₂(γ(t) 1) = γ(t) 2`)
and satisfying `dx₀/dx₁ = V₀/V₁` and `dx₂/dx₁ = V₂/V₁` on `U` (without extra function or
differentiability binders). -/
theorem exists_streamline_reduced_dx1_local {V : ℝ → Vec3 → Vec3} {μ : ℝ} {γ : ℝ → Vec3}
    {I : Set ℝ} {t₀ : ℝ} (hI : IsOpen I) (ht₀ : t₀ ∈ I)
    (hγ : ∀ t ∈ I, HasDerivAt γ (V μ (γ t)) t)
    (hV_cont : ContinuousOn (fun t ↦ V μ (γ t)) I) (hV1 : V μ (γ t₀) 1 ≠ 0) :
    ∃ (U J : Set ℝ) (x₀ x₂ : ℝ → ℝ),
      IsOpen U ∧ γ t₀ 1 ∈ U ∧ IsOpen J ∧ t₀ ∈ J ∧ J ⊆ I ∧
      (∀ t ∈ J, γ t 1 ∈ U ∧ x₀ (γ t 1) = γ t 0 ∧ x₂ (γ t 1) = γ t 2) ∧
      (∀ x₁ ∈ U, V μ (vec3 (x₀ x₁) x₁ (x₂ x₁)) 1 ≠ 0) ∧
      ContDiffOn ℝ 1 x₀ U ∧ ContDiffOn ℝ 1 x₂ U ∧
      (∀ t ∈ J, deriv x₀ (γ t 1) = V μ (γ t) 0 / V μ (γ t) 1 ∧
        deriv x₂ (γ t 1) = V μ (γ t) 2 / V μ (γ t) 1) ∧
      (∀ x₁ ∈ U,
        HasDerivAt x₀
          (V μ (vec3 (x₀ x₁) x₁ (x₂ x₁)) 0 / V μ (vec3 (x₀ x₁) x₁ (x₂ x₁)) 1) x₁ ∧
        HasDerivAt x₂
          (V μ (vec3 (x₀ x₁) x₁ (x₂ x₁)) 2 / V μ (vec3 (x₀ x₁) x₁ (x₂ x₁)) 1) x₁) := by
  obtain ⟨U, J, τ, hU_open, hx₁_U, hJ_open, ht₀_J, hJ_I, hJ_maps, hU_maps, _, hcoords⟩ :=
    streamline_local_coord_inv 1 hI ht₀ hγ hV_cont hV1
  let x₀ : ℝ → ℝ := fun x₁ ↦ γ (τ x₁) 0
  let x₂ : ℝ → ℝ := fun x₁ ↦ γ (τ x₁) 2
  have hvec : ∀ x₁ ∈ U, γ (τ x₁) = vec3 (x₀ x₁) x₁ (x₂ x₁) := fun x₁ hx₁ ↦ by
    apply ext_vec3 <;> simp [x₀, x₂, (hU_maps x₁ hx₁).2.1]
  obtain ⟨hx₀_cd, hx₀_d⟩ := hcoords 0
  obtain ⟨hx₂_cd, hx₂_d⟩ := hcoords 2
  have hJ_graph : ∀ t ∈ J, γ t 1 ∈ U ∧ x₀ (γ t 1) = γ t 0 ∧ x₂ (γ t 1) = γ t 2 :=
    fun t ht ↦ ⟨(hJ_maps t ht).1, by simp [x₀, (hJ_maps t ht).2],
      by simp [x₂, (hJ_maps t ht).2]⟩
  have hV1_J : ∀ t ∈ J, V μ (γ t) 1 ≠ 0 := fun t ht ↦ by
    have hne := (hU_maps (γ t 1) (hJ_maps t ht).1).2.2
    rwa [(hJ_maps t ht).2] at hne
  have hred := streamline_reduced_dx1 hJ_open (fun t ht ↦ hγ t (hJ_I ht)) hV1_J
    (fun t ht ↦ (hJ_graph t ht).2.1) (fun t ht ↦ (hJ_graph t ht).2.2)
    (fun t ht ↦ (hx₀_d (γ t 1) (hJ_maps t ht).1).differentiableAt)
    (fun t ht ↦ (hx₂_d (γ t 1) (hJ_maps t ht).1).differentiableAt)
  refine ⟨U, J, x₀, x₂, hU_open, hx₁_U, hJ_open, ht₀_J, hJ_I, hJ_graph,
    fun x₁ hx₁ ↦ by rw [← hvec x₁ hx₁]; exact (hU_maps x₁ hx₁).2.2,
    hx₀_cd, hx₂_cd, hred, fun x₁ hx₁ ↦ ⟨?_, ?_⟩⟩
  · have h := hx₀_d x₁ hx₁; rwa [hvec x₁ hx₁] at h
  · have h := hx₂_d x₁ hx₁; rwa [hvec x₁ hx₁] at h

/-- The $x_l$-nullcline $\{x \in \Lambda \mid V_l(x; \mu) = 0\}$ in $\Lambda \subset \mathbb{R}^3$.
-/
def nullclineOn (V : ℝ → Vec3 → Vec3) (μ : ℝ) (l : Fin 3) (Λ : Set Vec3) : Set Vec3 :=
  {x ∈ Λ | V μ x l = 0}

/-- Unfolding lemma for `nullclineOn`. -/
theorem nullclineOn_def (V : ℝ → Vec3 → Vec3) (μ : ℝ) (l : Fin 3) (Λ : Set Vec3) :
    nullclineOn V μ l Λ = {x ∈ Λ | V μ x l = 0} := by rfl

/-- When $h(\cdot; \mu)$ is differentiable on $\Lambda$, the zeros of a gradient field
$\vec V = \nabla h(\cdot; \mu)$ in $\Lambda$ coincide with the critical set of $h(\cdot; \mu)$
in $\Lambda$. -/
theorem equilibriaSetOn_gradient_eq_criticalSetOn (h : ℝ → Vec3 → ℝ) (μ : ℝ)
    (Λ : Set Vec3) (hh : ∀ x ∈ Λ, DifferentiableAt ℝ (h μ) x) :
    equilibriaSetOn (gradient (h μ)) Λ = criticalSetOn (h μ) Λ := by
  ext x
  exact ⟨fun ⟨hx, hg⟩ ↦ ⟨hx, hh x hx, hg⟩, fun ⟨hx, _, hg⟩ ↦ ⟨hx, hg⟩⟩

/-- Unconditionally for all $\Lambda \subset \mathbb{R}^3$, the intersection of the $x_0$-,
$x_1$-, and $x_2$-nullclines in $\Lambda$ equals the set of equilibria in $\Lambda$. -/
theorem iInter_nullclineOn_eq_equilibriaSetOn (V : ℝ → Vec3 → Vec3) (μ : ℝ) (Λ : Set Vec3) :
    (⋂ l : Fin 3, nullclineOn V μ l Λ) = equilibriaSetOn (V μ) Λ := by
  ext x
  simp only [mem_iInter, nullclineOn, mem_equilibriaSetOn_iff, mem_ofPred_eq]
  refine ⟨fun h ↦ ⟨(h 0).1, ?_⟩, fun ⟨hxΛ, hV⟩ l ↦ ⟨hxΛ, by simp [hV]⟩⟩
  apply ext_vec3 <;> exact (h _).2

/-! ### 2. Vekua-Type Meridional Systems, 3×3 Meridional Jacobian, and Characteristic Roots -/

/-- Vekua-type meridional system in the $(x_0, \rho)$ meridian half-plane for `(u₀, uRho)`. -/
def IsVekuaMeridionalPairOn (α : ℝ) (u₀ uRho : Vec2 → ℝ) (U : Set Vec2) : Prop :=
  ∀ p ∈ U,
    p 1 * (partialDeriv 0 u₀ p - partialDeriv 1 uRho p) + (α - 1) * uRho p = 0 ∧
      partialDeriv 1 u₀ p = -partialDeriv 0 uRho p

/-- Unfolding lemma for `IsVekuaMeridionalPairOn`. -/
theorem isVekuaMeridionalPairOn_def (α : ℝ) (u₀ uRho : Vec2 → ℝ) (U : Set Vec2) :
    IsVekuaMeridionalPairOn α u₀ uRho U ↔
      ∀ p ∈ U,
        p 1 * (partialDeriv 0 u₀ p - partialDeriv 1 uRho p) + (α - 1) * uRho p = 0 ∧
          partialDeriv 1 u₀ p = -partialDeriv 0 uRho p := by
  exact Iff.rfl

/-- Velocity-form meridional system in the $(x_0, \rho)$ meridian half-plane for `(V₀, VRho)`. -/
@[expose] def IsMeridionalVelocityPairOn (α : ℝ) (V₀ VRho : Vec2 → ℝ) (U : Set Vec2) : Prop :=
  ∀ p ∈ U,
    p 1 * (partialDeriv 0 V₀ p + partialDeriv 1 VRho p) - (α - 1) * VRho p = 0 ∧
      partialDeriv 1 V₀ p = partialDeriv 0 VRho p

/-- Under $(u_0, u_\rho) = (V_0, -V_\rho)$, the Vekua meridional system for `(u₀, uRho)` is
equivalent to the velocity meridional system for `(V₀, VRho)`. -/
theorem isVekuaMeridionalPairOn_neg_iff (α : ℝ) (V₀ VRho : Vec2 → ℝ) (U : Set Vec2) :
    IsVekuaMeridionalPairOn α V₀ (fun p ↦ -VRho p) U ↔ IsMeridionalVelocityPairOn α V₀ VRho U := by
  refine forall₂_congr fun p _ ↦ ?_
  simp only [partialDeriv_neg]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- 3D meridional vector field $\vec V = (V_0(x_0, \rho), (x_1/\rho) V_\rho(x_0, \rho),
(x_2/\rho) V_\rho(x_0, \rho))$ lifted from `(V₀, VRho)` on the meridian plane. -/
@[expose] def meridionalField3 (V₀ VRho : Vec2 → ℝ) (x : Vec3) : Vec3 :=
  vec3 (V₀ (vec2 (x 0) (cylRho x)))
    (x 1 / cylRho x * VRho (vec2 (x 0) (cylRho x)))
    (x 2 / cylRho x * VRho (vec2 (x 0) (cylRho x)))

/-- Explicit $3 \times 3$ Jacobian matrix of a potential meridional field in $\mathbb{R}^3$. -/
@[expose] def meridionalJacobianMatrix (α x₁ x₂ vr d₀vr d₁vr : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let ρ : ℝ := Real.sqrt (x₁ ^ 2 + x₂ ^ 2)
  ![![-d₁vr + (vr / ρ) * (α - 1), d₀vr * (x₁ / ρ), d₀vr * (x₂ / ρ)],
    ![d₀vr * (x₁ / ρ), d₁vr * (x₁ ^ 2 / ρ ^ 2) + (vr / ρ) * (x₂ ^ 2 / ρ ^ 2),
      (d₁vr - vr / ρ) * (x₁ * x₂ / ρ ^ 2)],
    ![d₀vr * (x₂ / ρ), (d₁vr - vr / ρ) * (x₁ * x₂ / ρ ^ 2),
      d₁vr * (x₂ ^ 2 / ρ ^ 2) + (vr / ρ) * (x₁ ^ 2 / ρ ^ 2)]]

private theorem contDiffAt_cylRho_pos {x : Vec3} (hx : 0 < cylRho x) :
    ContDiffAt ℝ 1 cylRho x := by
  have hsq : x 1 ^ 2 + x 2 ^ 2 ≠ 0 := by rw [← cylRho_sq]; exact (sq_pos_of_pos hx).ne'
  have hc : ContDiffAt ℝ 1 (fun y : Vec3 ↦ coord3CLM 1 y ^ 2 + coord3CLM 2 y ^ 2) x :=
    (((coord3CLM 1).contDiff.pow 2).add ((coord3CLM 2).contDiff.pow 2)).contDiffAt
  exact ((Real.contDiffAt_sqrt (n := 1) hsq)).comp x
    (hc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl))

private theorem partialDeriv_cylRho {x : Vec3} (hx : 0 < cylRho x) :
    DifferentiableAt ℝ cylRho x ∧
      partialDeriv 0 cylRho x = 0 ∧
      partialDeriv 1 cylRho x = x 1 / cylRho x ∧
      partialDeriv 2 cylRho x = x 2 / cylRho x := by
  have hdiff := (contDiffAt_cylRho_pos hx).differentiableAt one_ne_zero
  have hsq_pos : 0 < x 1 ^ 2 + x 2 ^ 2 := by rw [← cylRho_sq]; exact sq_pos_of_pos hx
  have hpoly_fd : HasFDerivAt (fun y : Vec3 ↦ y 1 ^ 2 + y 2 ^ 2)
      ((coord3CLM 1 x • coord3CLM 1 + coord3CLM 1 x • coord3CLM 1) +
        (coord3CLM 2 x • coord3CLM 2 + coord3CLM 2 x • coord3CLM 2)) x := by
    simp only [sq]
    exact ((coord3CLM 1).hasFDerivAt.mul (coord3CLM 1).hasFDerivAt).add
      ((coord3CLM 2).hasFDerivAt.mul (coord3CLM 2).hasFDerivAt)
  have hs := Real.hasDerivAt_sqrt hsq_pos.ne'
  have hp : ∀ i : Fin 3, partialDeriv i cylRho x =
      partialDeriv i (fun y : Vec3 ↦ y 1 ^ 2 + y 2 ^ 2) x / (2 * cylRho x) := fun i ↦ by
    change partialDeriv i (fun y : Vec3 ↦ Real.sqrt (y 1 ^ 2 + y 2 ^ 2)) x = _
    rw [partialDeriv_comp_real i hs.differentiableAt hpoly_fd.differentiableAt, hs.deriv,
      ← cylRho_def]
    ring
  have hp0 : partialDeriv 0 (fun y : Vec3 ↦ y 1 ^ 2 + y 2 ^ 2) x = 0 := by
    rw [partialDeriv_def, hpoly_fd.fderiv]; simp [coord3CLM, coordCLM, EuclideanSpace.proj]
  have hp1 : partialDeriv 1 (fun y : Vec3 ↦ y 1 ^ 2 + y 2 ^ 2) x = 2 * x 1 := by
    rw [partialDeriv_def, hpoly_fd.fderiv]; simp [coord3CLM, coordCLM, EuclideanSpace.proj]; ring
  have hp2 : partialDeriv 2 (fun y : Vec3 ↦ y 1 ^ 2 + y 2 ^ 2) x = 2 * x 2 := by
    rw [partialDeriv_def, hpoly_fd.fderiv]; simp [coord3CLM, coordCLM, EuclideanSpace.proj]; ring
  refine ⟨hdiff, ?_, ?_, ?_⟩
  · rw [hp 0, hp0]; ring
  · rw [hp 1, hp1]; field_simp [hx.ne']
  · rw [hp 2, hp2]; field_simp [hx.ne']

private def meridianMap (x : Vec3) : Vec2 := vec2 (x 0) (cylRho x)

private def vec2PairCLM : (ℝ × ℝ) →L[ℝ] Vec2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p ↦ vec2 p.1 p.2
      map_add' := fun a b ↦ by apply ext_vec2 <;> simp
      map_smul' := fun r a ↦ by apply ext_vec2 <;> simp }

private theorem hasFDerivAt_meridianMap {x : Vec3} (hx : 0 < cylRho x) :
    HasFDerivAt meridianMap
      (vec2PairCLM.comp ((coord3CLM 0).prod (fderiv ℝ cylRho x))) x := by
  have hpair : HasFDerivAt (fun y : Vec3 ↦ (y 0, cylRho y))
      ((coord3CLM 0).prod (fderiv ℝ cylRho x)) x :=
    (coord3CLM 0).hasFDerivAt.prodMk (partialDeriv_cylRho hx).1.hasFDerivAt
  have hcomp := vec2PairCLM.hasFDerivAt.comp x hpair
  have hfn : (vec2PairCLM ∘ fun y : Vec3 ↦ (y 0, cylRho y)) = meridianMap := by
    funext y; rfl
  rwa [hfn] at hcomp

private theorem partialDeriv_meridianMap_comp {f : Vec2 → ℝ} {x : Vec3}
    (hx : 0 < cylRho x) (hf : DifferentiableAt ℝ f (vec2 (x 0) (cylRho x))) :
    DifferentiableAt ℝ (fun y : Vec3 ↦ f (vec2 (y 0) (cylRho y))) x ∧
      partialDeriv 0 (fun y : Vec3 ↦ f (vec2 (y 0) (cylRho y))) x =
        partialDeriv 0 f (vec2 (x 0) (cylRho x)) ∧
      partialDeriv 1 (fun y : Vec3 ↦ f (vec2 (y 0) (cylRho y))) x =
        (x 1 / cylRho x) * partialDeriv 1 f (vec2 (x 0) (cylRho x)) ∧
      partialDeriv 2 (fun y : Vec3 ↦ f (vec2 (y 0) (cylRho y))) x =
        (x 2 / cylRho x) * partialDeriv 1 f (vec2 (x 0) (cylRho x)) := by
  have hm := hasFDerivAt_meridianMap hx
  have hcomp : HasFDerivAt (fun y : Vec3 ↦ f (meridianMap y))
      ((fderiv ℝ f (meridianMap x)).comp _) x := hf.hasFDerivAt.comp x hm
  have heval : ∀ i : Fin 3, partialDeriv i (fun y : Vec3 ↦ f (vec2 (y 0) (cylRho y))) x =
      fderiv ℝ f (vec2 (x 0) (cylRho x))
        (vec2 (if i = 0 then 1 else 0) (partialDeriv i cylRho x)) := fun i ↦ by
    change partialDeriv i (fun y : Vec3 ↦ f (meridianMap y)) x = _
    rw [partialDeriv_def, hcomp.fderiv]
    simp only [ContinuousLinearMap.comp_apply, vec2PairCLM, LinearMap.coe_toContinuousLinearMap']
    congr 1
    apply ext_vec2
    · simp only [ContinuousLinearMap.prod_apply,
        coord3CLM, coordCLM, EuclideanSpace.proj, Fin.isValue]
      fin_cases i <;> simp
    · simp only [ContinuousLinearMap.prod_apply, partialDeriv_def]
      rfl
  have hdecomp : ∀ a b : ℝ,
      vec2 a b = a • EuclideanSpace.single (0 : Fin 2) 1 +
        b • EuclideanSpace.single (1 : Fin 2) 1 := fun a b ↦ by
    apply ext_vec2 <;> simp
  have hlin : ∀ a b : ℝ,
      fderiv ℝ f (vec2 (x 0) (cylRho x)) (vec2 a b) =
        a * partialDeriv 0 f (vec2 (x 0) (cylRho x)) +
          b * partialDeriv 1 f (vec2 (x 0) (cylRho x)) := fun a b ↦ by
    rw [hdecomp a b, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, partialDeriv_def,
      partialDeriv_def]
  obtain ⟨_, hp0, hp1, hp2⟩ := partialDeriv_cylRho hx
  refine ⟨hcomp.differentiableAt, ?_, ?_, ?_⟩
  · rw [heval 0, hp0, hlin]; simp
  · rw [heval 1, hp1, hlin]; simp
  · rw [heval 2, hp2, hlin]; simp

/-- On open `U ⊆ {p : Vec2 | 0 < p 1}`, the lifted 3D meridional field `meridionalField3 V₀ VRho`
satisfies the cylindrically layered potential system on the preimage domain iff `(V₀, VRho)` solves
the 2D meridional velocity system on `U`, and its Jacobian matrix equals `meridionalJacobianMatrix`.
-/
theorem meridionalField3_isCylLayered_and_jacobian {α : ℝ} {V₀ VRho : Vec2 → ℝ} {U : Set Vec2}
    (hU : IsOpen U) (hU_pos : ∀ p ∈ U, 0 < p 1)
    (hV₀ : ContDiffOn ℝ 1 V₀ U) (hVRho : ContDiffOn ℝ 1 VRho U) :
    let Ω : Set Vec3 := {x : Vec3 | vec2 (x 0) (cylRho x) ∈ U}
    (IsCylLayeredPotentialFieldOn α (meridionalField3 V₀ VRho) Ω ↔
      IsMeridionalVelocityPairOn α V₀ VRho U) ∧
      ∀ x ∈ Ω, IsMeridionalVelocityPairOn α V₀ VRho U →
        jacobianMatrix (meridionalField3 V₀ VRho) x =
          meridionalJacobianMatrix α (x 1) (x 2) (VRho (vec2 (x 0) (cylRho x)))
            (partialDeriv 0 VRho (vec2 (x 0) (cylRho x)))
            (partialDeriv 1 VRho (vec2 (x 0) (cylRho x))) := by
  intro Ω
  have hx_pos : ∀ x ∈ Ω, 0 < cylRho x := fun x hx ↦ hU_pos (vec2 (x 0) (cylRho x)) hx
  have hderivs : ∀ x ∈ Ω,
      let p := vec2 (x 0) (cylRho x)
      let ρ := cylRho x
      let vr := VRho p
      let d₀v0 := partialDeriv 0 V₀ p
      let d₁v0 := partialDeriv 1 V₀ p
      let d₀vr := partialDeriv 0 VRho p
      let d₁vr := partialDeriv 1 VRho p
      partialDeriv 0 (fun y ↦ meridionalField3 V₀ VRho y 0) x = d₀v0 ∧
      partialDeriv 1 (fun y ↦ meridionalField3 V₀ VRho y 0) x = (x 1 / ρ) * d₁v0 ∧
      partialDeriv 2 (fun y ↦ meridionalField3 V₀ VRho y 0) x = (x 2 / ρ) * d₁v0 ∧
      partialDeriv 0 (fun y ↦ meridionalField3 V₀ VRho y 1) x = d₀vr * (x 1 / ρ) ∧
      partialDeriv 1 (fun y ↦ meridionalField3 V₀ VRho y 1) x =
        d₁vr * (x 1 ^ 2 / ρ ^ 2) + (vr / ρ) * (x 2 ^ 2 / ρ ^ 2) ∧
      partialDeriv 2 (fun y ↦ meridionalField3 V₀ VRho y 1) x =
        (d₁vr - vr / ρ) * (x 1 * x 2 / ρ ^ 2) ∧
      partialDeriv 0 (fun y ↦ meridionalField3 V₀ VRho y 2) x = d₀vr * (x 2 / ρ) ∧
      partialDeriv 1 (fun y ↦ meridionalField3 V₀ VRho y 2) x =
        (d₁vr - vr / ρ) * (x 1 * x 2 / ρ ^ 2) ∧
      partialDeriv 2 (fun y ↦ meridionalField3 V₀ VRho y 2) x =
        d₁vr * (x 2 ^ 2 / ρ ^ 2) + (vr / ρ) * (x 1 ^ 2 / ρ ^ 2) := by
    intro x hx
    have hρ : 0 < cylRho x := hx_pos x hx
    have hρ_ne : cylRho x ≠ 0 := hρ.ne'
    have hρ_sq : cylRho x ^ 2 = x 1 ^ 2 + x 2 ^ 2 := cylRho_sq x
    have hv0d : DifferentiableAt ℝ V₀ (vec2 (x 0) (cylRho x)) :=
      (hV₀.contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
    have hvrd : DifferentiableAt ℝ VRho (vec2 (x 0) (cylRho x)) :=
      (hVRho.contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
    obtain ⟨_, h0_0, h0_1, h0_2⟩ := partialDeriv_meridianMap_comp hρ hv0d
    obtain ⟨hvr_diff, hvr_0, hvr_1, hvr_2⟩ := partialDeriv_meridianMap_comp hρ hvrd
    obtain ⟨hρ_diff, hρ_0, hρ_1, hρ_2⟩ := partialDeriv_cylRho hρ
    have hd1 : DifferentiableAt ℝ (fun y : Vec3 ↦ y 1) x := (coord3CLM 1).differentiableAt
    have hd2 : DifferentiableAt ℝ (fun y : Vec3 ↦ y 2) x := (coord3CLM 2).differentiableAt
    have hq1 : DifferentiableAt ℝ (fun y : Vec3 ↦ y 1 / cylRho y) x := by
      have : (fun y : Vec3 ↦ y 1 / cylRho y) = fun y ↦ y 1 * (cylRho y)⁻¹ := by
        funext y; rw [div_eq_mul_inv]
      rw [this]; exact hd1.mul (hρ_diff.inv hρ_ne)
    have hq2 : DifferentiableAt ℝ (fun y : Vec3 ↦ y 2 / cylRho y) x := by
      have : (fun y : Vec3 ↦ y 2 / cylRho y) = fun y ↦ y 2 * (cylRho y)⁻¹ := by
        funext y; rw [div_eq_mul_inv]
      rw [this]; exact hd2.mul (hρ_diff.inv hρ_ne)
    have hq1_0 : partialDeriv 0 (fun y : Vec3 ↦ y 1 / cylRho y) x = 0 := by
      rw [partialDeriv_div 0 hd1 hρ_diff hρ_ne, hρ_0, partialDeriv_coord_ne (by decide)]; ring
    have hq1_1 : partialDeriv 1 (fun y : Vec3 ↦ y 1 / cylRho y) x = x 2 ^ 2 / cylRho x ^ 3 := by
      rw [partialDeriv_div 1 hd1 hρ_diff hρ_ne, hρ_1, partialDeriv_coord_same]
      field_simp [hρ_ne]; linarith [hρ_sq]
    have hq1_2 : partialDeriv 2 (fun y : Vec3 ↦ y 1 / cylRho y) x =
        -(x 1 * x 2) / cylRho x ^ 3 := by
      rw [partialDeriv_div 2 hd1 hρ_diff hρ_ne, hρ_2, partialDeriv_coord_ne (by decide)]
      field_simp [hρ_ne]; ring
    have hq2_0 : partialDeriv 0 (fun y : Vec3 ↦ y 2 / cylRho y) x = 0 := by
      rw [partialDeriv_div 0 hd2 hρ_diff hρ_ne, hρ_0, partialDeriv_coord_ne (by decide)]; ring
    have hq2_1 : partialDeriv 1 (fun y : Vec3 ↦ y 2 / cylRho y) x =
        -(x 1 * x 2) / cylRho x ^ 3 := by
      rw [partialDeriv_div 1 hd2 hρ_diff hρ_ne, hρ_1, partialDeriv_coord_ne (by decide)]
      field_simp [hρ_ne]; ring
    have hq2_2 : partialDeriv 2 (fun y : Vec3 ↦ y 2 / cylRho y) x = x 1 ^ 2 / cylRho x ^ 3 := by
      rw [partialDeriv_div 2 hd2 hρ_diff hρ_ne, hρ_2, partialDeriv_coord_same]
      field_simp [hρ_ne]; linarith [hρ_sq]
    simp only [meridionalField3, vec3_apply_zero, vec3_apply_one, vec3_apply_two]
    refine ⟨h0_0, h0_1, h0_2, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [partialDeriv_mul 0 hq1 hvr_diff, hq1_0, hvr_0]; ring
    · rw [partialDeriv_mul 1 hq1 hvr_diff, hq1_1, hvr_1]; field_simp [hρ_ne]; ring
    · rw [partialDeriv_mul 2 hq1 hvr_diff, hq1_2, hvr_2]; field_simp [hρ_ne]; ring
    · rw [partialDeriv_mul 0 hq2 hvr_diff, hq2_0, hvr_0]; ring
    · rw [partialDeriv_mul 1 hq2 hvr_diff, hq2_1, hvr_1]; field_simp [hρ_ne]; ring
    · rw [partialDeriv_mul 2 hq2 hvr_diff, hq2_2, hvr_2]; field_simp [hρ_ne]; ring
  have hequiv : IsCylLayeredPotentialFieldOn α (meridionalField3 V₀ VRho) Ω ↔
      IsMeridionalVelocityPairOn α V₀ VRho U := by
    constructor
    · intro hCyl p hpU
      let x : Vec3 := vec3 (p 0) (p 1) 0
      have hp1 : 0 < p 1 := hU_pos p hpU
      have hρx : cylRho x = p 1 := by simp [x, cylRho_vec3, Real.sqrt_sq hp1.le]
      have hx_mem : x ∈ Ω := by
        change vec2 (x 0) (cylRho x) ∈ U
        rwa [hρx, show vec2 (x 0) (p 1) = p by apply ext_vec2 <;> simp [x]]
      obtain ⟨d00, d01, _, d10, d11, _, _, _, d22⟩ := hderivs x hx_mem
      have hx_eq : vec2 (x 0) (cylRho x) = p := by apply ext_vec2 <;> simp [x, hρx]
      have hx1 : x 1 = p 1 := rfl
      have hx2 : x 2 = 0 := rfl
      obtain ⟨hdiv, hcurl⟩ := hCyl x hx_mem
      rw [curl3_eq_zero_iff] at hcurl
      rw [div3_def, d00, d11, d22] at hdiv
      simp only [meridionalField3, vec3_apply_one, vec3_apply_two, hρx, hx1, hx2] at hdiv
      have hdiv' : p 1 * (partialDeriv 0 V₀ p + partialDeriv 1 VRho p) - (α - 1) * VRho p = 0 := by
        have hx0p : x 0 = p 0 := rfl
        have hpeq : vec2 (p 0) (p 1) = p := by apply ext_vec2 <;> rfl
        rw [hx0p, hpeq] at hdiv
        field_simp [hp1.ne'] at hdiv
        have hmul2 : p 1 ^ 3 *
            (p 1 * (partialDeriv 0 V₀ p + partialDeriv 1 VRho p) - (α - 1) * VRho p) = 0 := by
          linear_combination p 1 * hdiv
        exact (mul_eq_zero.mp hmul2).resolve_left (pow_ne_zero 3 hp1.ne')
      have h01 := hcurl.1
      rw [d10, d01, hx_eq, hρx, hx1] at h01
      simp only [div_self hp1.ne', mul_one, one_mul] at h01
      exact ⟨hdiv', h01.symm⟩
    · intro hPair x hx
      obtain ⟨d00, d01, d02, d10, d11, d12, d20, d21, d22⟩ := hderivs x hx
      obtain ⟨hpair1, hpair2⟩ := hPair (vec2 (x 0) (cylRho x)) hx
      have hρ : 0 < cylRho x := hx_pos x hx
      have hρ_ne : cylRho x ≠ 0 := hρ.ne'
      have hρ_sq : cylRho x ^ 2 = x 1 ^ 2 + x 2 ^ 2 := cylRho_sq x
      have hρ1 : vec2 (x 0) (cylRho x) 1 = cylRho x := rfl
      rw [hρ1] at hpair1
      refine ⟨?_, ?_⟩
      · rw [div3_def, d00, d11, d22]
        simp only [meridionalField3, vec3_apply_one, vec3_apply_two]
        have hd0 : partialDeriv 0 V₀ (vec2 (x 0) (cylRho x)) =
            (α - 1) * VRho (vec2 (x 0) (cylRho x)) / cylRho x -
              partialDeriv 1 VRho (vec2 (x 0) (cylRho x)) := by
          rw [eq_sub_iff_add_eq]; field_simp [hρ_ne]; linarith
        rw [hd0]; field_simp [hρ_ne]
        linear_combination (partialDeriv 1 VRho (vec2 (x 0) (cylRho x)) * cylRho x +
          VRho (vec2 (x 0) (cylRho x)) * (1 - α)) * hρ_sq.symm
      · rw [curl3_eq_zero_iff, d01, d02, d10, d12, d20, d21, hpair2]
        exact ⟨by ring, by ring, by ring⟩
  refine ⟨hequiv, fun x hx hPair ↦ ?_⟩
  obtain ⟨d00, d01, d02, d10, d11, d12, d20, d21, d22⟩ := hderivs x hx
  obtain ⟨hpair1, hpair2⟩ := hPair (vec2 (x 0) (cylRho x)) hx
  have hρ_ne : cylRho x ≠ 0 := (hx_pos x hx).ne'
  have hρ1 : vec2 (x 0) (cylRho x) 1 = cylRho x := rfl
  rw [hρ1] at hpair1
  have hd0 : partialDeriv 0 V₀ (vec2 (x 0) (cylRho x)) =
      -partialDeriv 1 VRho (vec2 (x 0) (cylRho x)) +
        VRho (vec2 (x 0) (cylRho x)) / cylRho x * (α - 1) := by
    field_simp [hρ_ne]; linarith
  ext l m; fin_cases l <;> fin_cases m <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, jacobianMatrix_apply] <;>
    first | (rw [d00, hd0]; rfl) | (rw [d01, hpair2, mul_comm]; rfl) |
      (rw [d02, hpair2, mul_comm]; rfl) | (rw [d10]; rfl) | (rw [d11]; rfl) | (rw [d12]; rfl) |
      (rw [d20]; rfl) | (rw [d21]; rfl) | (rw [d22]; rfl)

/-- Discriminant radicand appearing in the meridional characteristic roots. -/
@[expose] def meridionalDiscriminant (α x₁ x₂ vr d₀vr d₁vr : ℝ) : ℝ :=
  let ρ : ℝ := Real.sqrt (x₁ ^ 2 + x₂ ^ 2)
  (α - 1) ^ 2 / 4 * (vr / ρ) ^ 2 - (α - 1) * (vr / ρ) * d₁vr + d₀vr ^ 2 + d₁vr ^ 2

/-- Remark 11 (`Bryukhov-arXiv-15Sep26-3D.tex:1383-1392`): `meridionalDiscriminant` equals the
sum of two squares, hence is nonnegative. -/
theorem meridionalDiscriminant_eq_sum_sq (α x₁ x₂ vr d₀vr d₁vr : ℝ) :
    let ρ : ℝ := Real.sqrt (x₁ ^ 2 + x₂ ^ 2)
    meridionalDiscriminant α x₁ x₂ vr d₀vr d₁vr =
        d₀vr ^ 2 + ((α - 1) / 2 * (vr / ρ) - d₁vr) ^ 2 ∧
      0 ≤ meridionalDiscriminant α x₁ x₂ vr d₀vr d₁vr := by
  dsimp only [meridionalDiscriminant]
  have heq : (α - 1) ^ 2 / 4 * (vr / Real.sqrt (x₁ ^ 2 + x₂ ^ 2)) ^ 2 -
      (α - 1) * (vr / Real.sqrt (x₁ ^ 2 + x₂ ^ 2)) * d₁vr + d₀vr ^ 2 + d₁vr ^ 2 =
      d₀vr ^ 2 + ((α - 1) / 2 * (vr / Real.sqrt (x₁ ^ 2 + x₂ ^ 2)) - d₁vr) ^ 2 := by ring
  exact ⟨heq, by rw [heq]; positivity⟩

/-- Characteristic root $\lambda_0 = V_\rho / \rho$ of `meridionalJacobianMatrix`. -/
@[expose] def meridionalEig0 (x₁ x₂ vr : ℝ) : ℝ := vr / Real.sqrt (x₁ ^ 2 + x₂ ^ 2)

/-- Characteristic root $\lambda_1$ (plus branch) of `meridionalJacobianMatrix`. -/
@[expose] def meridionalEig1 (α x₁ x₂ vr d₀vr d₁vr : ℝ) : ℝ :=
  (α - 1) / 2 * (vr / Real.sqrt (x₁ ^ 2 + x₂ ^ 2)) +
    Real.sqrt (meridionalDiscriminant α x₁ x₂ vr d₀vr d₁vr)

/-- Characteristic root $\lambda_2$ (minus branch) of `meridionalJacobianMatrix`. -/
@[expose] def meridionalEig2 (α x₁ x₂ vr d₀vr d₁vr : ℝ) : ℝ :=
  (α - 1) / 2 * (vr / Real.sqrt (x₁ ^ 2 + x₂ ^ 2)) -
    Real.sqrt (meridionalDiscriminant α x₁ x₂ vr d₀vr d₁vr)

/-- Explicit principal invariants and characteristic polynomial of `meridionalJacobianMatrix`
(`characteristic lambda-alpha`, `Bryukhov-arXiv-15Sep26-3D.tex:1360-1369`). -/
theorem meridionalJacobianMatrix_charpoly {α x₁ x₂ vr d₀vr d₁vr : ℝ} (hρ : 0 < x₁ ^ 2 + x₂ ^ 2) :
    let ρ : ℝ := Real.sqrt (x₁ ^ 2 + x₂ ^ 2)
    (meridionalJacobianMatrix α x₁ x₂ vr d₀vr d₁vr).charpoly =
      X ^ 3 - C (α * (vr / ρ)) * X ^ 2 -
        C (d₀vr ^ 2 + d₁vr ^ 2 - (α - 1) * (vr / ρ) * d₁vr -
          (α - 1) * (vr / ρ) ^ 2) * X +
        C ((vr / ρ) * (d₀vr ^ 2 + d₁vr ^ 2 - (α - 1) * (vr / ρ) * d₁vr)) := by
  let ρ : ℝ := Real.sqrt (x₁ ^ 2 + x₂ ^ 2)
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr hρ
  have hρ_ne : ρ ≠ 0 := hρ_pos.ne'
  have hρ_sq : ρ ^ 2 = x₁ ^ 2 + x₂ ^ 2 := Real.sq_sqrt hρ.le
  let M := meridionalJacobianMatrix α x₁ x₂ vr d₀vr d₁vr
  have hSymm : M.IsSymm := by
    ext l m; fin_cases l <;> fin_cases m <;> rfl
  have hI : invariantI M = α * (vr / ρ) := by
    rw [invariantI_eq_add_diag]
    simp only [M, meridionalJacobianMatrix, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    change (-d₁vr + vr / ρ * (α - 1)) +
      (d₁vr * (x₁ ^ 2 / ρ ^ 2) + vr / ρ * (x₂ ^ 2 / ρ ^ 2)) +
      (d₁vr * (x₂ ^ 2 / ρ ^ 2) + vr / ρ * (x₁ ^ 2 / ρ ^ 2)) = α * (vr / ρ)
    have hsum_sq : x₁ ^ 2 + x₂ ^ 2 = ρ ^ 2 := hρ_sq.symm
    have hlin : x₁ ^ 2 = ρ ^ 2 - x₂ ^ 2 := by linarith
    field_simp [hρ_ne]
    rw [hlin]; ring
  have hII : invariantII M =
      -(d₀vr ^ 2 + d₁vr ^ 2 - (α - 1) * (vr / ρ) * d₁vr - (α - 1) * (vr / ρ) ^ 2) := by
    rw [invariantII_of_isSymm hSymm]
    simp only [M, meridionalJacobianMatrix, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    change (-d₁vr + vr / ρ * (α - 1)) *
        (d₁vr * (x₁ ^ 2 / ρ ^ 2) + vr / ρ * (x₂ ^ 2 / ρ ^ 2)) +
      (-d₁vr + vr / ρ * (α - 1)) *
        (d₁vr * (x₂ ^ 2 / ρ ^ 2) + vr / ρ * (x₁ ^ 2 / ρ ^ 2)) +
      (d₁vr * (x₁ ^ 2 / ρ ^ 2) + vr / ρ * (x₂ ^ 2 / ρ ^ 2)) *
        (d₁vr * (x₂ ^ 2 / ρ ^ 2) + vr / ρ * (x₁ ^ 2 / ρ ^ 2)) -
      (d₀vr * (x₁ / ρ)) ^ 2 - (d₀vr * (x₂ / ρ)) ^ 2 -
      ((d₁vr - vr / ρ) * (x₁ * x₂ / ρ ^ 2)) ^ 2 = _
    have hlin : x₁ ^ 2 = ρ ^ 2 - x₂ ^ 2 := by linarith [hρ_sq]
    field_simp [hρ_ne]
    rw [hlin]; ring
  have hIII : invariantIII M =
      -(vr / ρ * (d₀vr ^ 2 + d₁vr ^ 2 - (α - 1) * (vr / ρ) * d₁vr)) := by
    rw [invariantIII_of_isSymm hSymm]
    simp only [M, meridionalJacobianMatrix, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    change (-d₁vr + vr / ρ * (α - 1)) *
        (d₁vr * (x₁ ^ 2 / ρ ^ 2) + vr / ρ * (x₂ ^ 2 / ρ ^ 2)) *
        (d₁vr * (x₂ ^ 2 / ρ ^ 2) + vr / ρ * (x₁ ^ 2 / ρ ^ 2)) +
      2 * (d₀vr * (x₁ / ρ)) * (d₀vr * (x₂ / ρ)) * ((d₁vr - vr / ρ) * (x₁ * x₂ / ρ ^ 2)) -
      (-d₁vr + vr / ρ * (α - 1)) * ((d₁vr - vr / ρ) * (x₁ * x₂ / ρ ^ 2)) ^ 2 -
      (d₁vr * (x₁ ^ 2 / ρ ^ 2) + vr / ρ * (x₂ ^ 2 / ρ ^ 2)) * (d₀vr * (x₂ / ρ)) ^ 2 -
      (d₁vr * (x₂ ^ 2 / ρ ^ 2) + vr / ρ * (x₁ ^ 2 / ρ ^ 2)) * (d₀vr * (x₁ / ρ)) ^ 2 = _
    have hlin : x₁ ^ 2 = ρ ^ 2 - x₂ ^ 2 := by linarith [hρ_sq]
    field_simp [hρ_ne]
    rw [hlin]; ring
  rw [charpoly_fin_three_eq_invariants M, hI, hII, hIII]
  simp only [map_neg]
  ring

/-- Theorem 5 (`Roots-alpha`, `Bryukhov-arXiv-15Sep26-3D.tex:1371-1382`): factorization of
`meridionalJacobianMatrix.charpoly` into linear factors over `ℝ`, exact root multiset, and
determinant formula in terms of `(λ₀, λ₁, λ₂)`. -/
theorem meridionalJacobianMatrix_charpoly_roots {α x₁ x₂ vr d₀vr d₁vr : ℝ}
    (hρ : 0 < x₁ ^ 2 + x₂ ^ 2) :
    let l0 := meridionalEig0 x₁ x₂ vr
    let l1 := meridionalEig1 α x₁ x₂ vr d₀vr d₁vr
    let l2 := meridionalEig2 α x₁ x₂ vr d₀vr d₁vr
    let ρ : ℝ := Real.sqrt (x₁ ^ 2 + x₂ ^ 2)
    (meridionalJacobianMatrix α x₁ x₂ vr d₀vr d₁vr).charpoly =
        (X - C l0) * (X - C l1) * (X - C l2) ∧
      (meridionalJacobianMatrix α x₁ x₂ vr d₀vr d₁vr).charpoly.roots = {l0, l1, l2} ∧
      (meridionalJacobianMatrix α x₁ x₂ vr d₀vr d₁vr).det = l0 * l1 * l2 ∧
      (meridionalJacobianMatrix α x₁ x₂ vr d₀vr d₁vr).det =
        -(vr / ρ) * (d₀vr ^ 2 + d₁vr ^ 2 - (α - 1) * (vr / ρ) * d₁vr) := by
  intro l0 l1 l2 ρ
  have hdisc := (meridionalDiscriminant_eq_sum_sq α x₁ x₂ vr d₀vr d₁vr).2
  have hsq : Real.sqrt (meridionalDiscriminant α x₁ x₂ vr d₀vr d₁vr) ^ 2 =
      (α - 1) ^ 2 / 4 * (vr / ρ) ^ 2 - (α - 1) * (vr / ρ) * d₁vr + d₀vr ^ 2 + d₁vr ^ 2 :=
    Real.sq_sqrt hdisc
  have hsum : l0 + l1 + l2 = α * (vr / ρ) := by
    simp only [l0, l1, l2, meridionalEig0, meridionalEig1, meridionalEig2, ρ]; ring
  have hpair : l0 * l1 + l0 * l2 + l1 * l2 =
      -(d₀vr ^ 2 + d₁vr ^ 2 - (α - 1) * (vr / ρ) * d₁vr - (α - 1) * (vr / ρ) ^ 2) := by
    simp only [l0, l1, l2, meridionalEig0, meridionalEig1, meridionalEig2, ρ]
    linear_combination -hsq
  have hprod : l0 * l1 * l2 =
      -(vr / ρ) * (d₀vr ^ 2 + d₁vr ^ 2 - (α - 1) * (vr / ρ) * d₁vr) := by
    simp only [l0, l1, l2, meridionalEig0, meridionalEig1, meridionalEig2, ρ]
    linear_combination -(vr / ρ) * hsq
  have hfac : (meridionalJacobianMatrix α x₁ x₂ vr d₀vr d₁vr).charpoly =
      (X - C l0) * (X - C l1) * (X - C l2) := by
    rw [meridionalJacobianMatrix_charpoly hρ]
    have hexp : (X - C l0) * (X - C l1) * (X - C l2) =
        X ^ 3 - C (l0 + l1 + l2) * X ^ 2 + C (l0 * l1 + l0 * l2 + l1 * l2) * X -
          C (l0 * l1 * l2) := by
      simp only [map_add, map_mul]; ring
    rw [hexp, hsum, hpair, hprod]
    dsimp only [ρ]
    simp only [map_neg, map_mul, map_sub, map_add, map_pow]
    ring
  have hroots : (meridionalJacobianMatrix α x₁ x₂ vr d₀vr d₁vr).charpoly.roots = {l0, l1, l2} := by
    rw [hfac, roots_mul (mul_ne_zero (mul_ne_zero (X_sub_C_ne_zero l0) (X_sub_C_ne_zero l1))
      (X_sub_C_ne_zero l2)), roots_mul (mul_ne_zero (X_sub_C_ne_zero l0) (X_sub_C_ne_zero l1)),
      roots_X_sub_C, roots_X_sub_C, roots_X_sub_C]
    rfl
  have hdet : (meridionalJacobianMatrix α x₁ x₂ vr d₀vr d₁vr).det = -(vr / ρ) *
      (d₀vr ^ 2 + d₁vr ^ 2 - (α - 1) * (vr / ρ) * d₁vr) := by
    have hcp := charpoly_fin_three_eq_invariants (meridionalJacobianMatrix α x₁ x₂ vr d₀vr d₁vr)
    rw [meridionalJacobianMatrix_charpoly hρ] at hcp
    have hc0 := congr_arg (fun p : ℝ[X] ↦ p.coeff 0) hcp
    simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C] at hc0
    norm_num at hc0
    rw [show invariantIII (meridionalJacobianMatrix α x₁ x₂ vr d₀vr d₁vr) =
      (meridionalJacobianMatrix α x₁ x₂ vr d₀vr d₁vr).det from rfl] at hc0
    dsimp only [ρ]
    linarith
  exact ⟨hfac, hroots, hdet.trans hprod.symm, hdet⟩

/-- Degenerate-point characterization of `meridionalJacobianMatrix` (`degenerate-alpha`,
`Bryukhov-arXiv-15Sep26-3D.tex:1414-1420`): $\det = 0$ iff $V_\rho = 0$ or
$(\partial_{x_0} V_\rho)^2 + (\partial_\rho V_\rho)^2 - (\alpha - 1)(V_\rho/\rho)
\partial_\rho V_\rho = 0$. -/
theorem meridionalJacobianMatrix_det_eq_zero_iff {α x₁ x₂ vr d₀vr d₁vr : ℝ}
    (hρ : 0 < x₁ ^ 2 + x₂ ^ 2) :
    let ρ : ℝ := Real.sqrt (x₁ ^ 2 + x₂ ^ 2)
    (meridionalJacobianMatrix α x₁ x₂ vr d₀vr d₁vr).det = 0 ↔
      vr = 0 ∨ d₀vr ^ 2 + d₁vr ^ 2 - (α - 1) * (vr / ρ) * d₁vr = 0 := by
  intro ρ
  have hρ_ne : Real.sqrt (x₁ ^ 2 + x₂ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hρ).ne'
  rw [(meridionalJacobianMatrix_charpoly_roots hρ).2.2.2, mul_eq_zero, neg_eq_zero,
    div_eq_zero_iff, or_iff_left hρ_ne]

/-! ### 3. Alpha-Meridional and Harmonic Meridional Mappings and Functions -/

/-- $\alpha$-meridional mapping of the first kind ($u = u_0 + i u_1 + j u_2$) for $\alpha \ne 0$
on a simply connected open domain $\Lambda \subset \{x \mid x_1 \ne 0 \land x_2 \ne 0\}$
(Definition 24, `Bryukhov-arXiv-15Sep26-3D.tex:1434-1442`). -/
@[expose] def IsAlphaMeridionalFirstKind (α : ℝ) (u : Vec3 → Vec3) (Λ : Set Vec3) : Prop :=
  α ≠ 0 ∧ IsOpen Λ ∧ IsSimplyConnected Λ ∧ (∀ x ∈ Λ, x 1 ≠ 0 ∧ x 2 ≠ 0) ∧
    ContDiffOn ℝ 1 u Λ ∧ IsAxialCRTripleOn α u Λ ∧ ∀ x ∈ Λ, x 2 * u x 1 = x 1 * u x 2

/-- $\alpha$-meridional mapping of the second kind ($\overline{u} = u_0 - i u_1 - j u_2$) for
$\alpha \ne 0$ on a simply connected open domain $\Lambda \subset \{x \mid x_1 \ne 0 \land
x_2 \ne 0\}$ (Definition 24, `Bryukhov-arXiv-15Sep26-3D.tex:1434-1442`). -/
@[expose] def IsAlphaMeridionalSecondKind (α : ℝ) (V : Vec3 → Vec3) (Λ : Set Vec3) : Prop :=
  α ≠ 0 ∧ IsOpen Λ ∧ IsSimplyConnected Λ ∧ (∀ x ∈ Λ, x 1 ≠ 0 ∧ x 2 ≠ 0) ∧
    ContDiffOn ℝ 1 V Λ ∧ IsAxialCRTripleOn α (conjField3 V) Λ ∧
    ∀ x ∈ Λ, x 2 * V x 1 = x 1 * V x 2

/-- Equivalence between `IsAlphaMeridionalSecondKind α V Λ` and
`IsAlphaMeridionalFirstKind α (conjField3 V) Λ`. -/
theorem isAlphaMeridionalSecondKind_iff_firstKind_conjField3 (α : ℝ) (V : Vec3 → Vec3)
    (Λ : Set Vec3) :
    IsAlphaMeridionalSecondKind α V Λ ↔ IsAlphaMeridionalFirstKind α (conjField3 V) Λ := by
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr contDiffOn_conjField3_iff.symm <|
      and_congr_right fun _ ↦ forall₂_congr fun x _ ↦ ?_
  simp only [conjField3_apply_one, conjField3_apply_two]
  constructor <;> intro h <;> linarith

/-- Equivalence between `IsAlphaMeridionalSecondKind α V Λ` and $C^1$ cylindrically layered
potential meridional fields $\vec V$ with $x_2 V_1 = x_1 V_2$ on $\Lambda$ (Remark 12,
`Bryukhov-arXiv-15Sep26-3D.tex:1444-1451`). -/
theorem isAlphaMeridionalSecondKind_iff_isCylLayeredPotentialFieldOn (α : ℝ) (V : Vec3 → Vec3)
    (Λ : Set Vec3) :
    IsAlphaMeridionalSecondKind α V Λ ↔
      α ≠ 0 ∧ IsOpen Λ ∧ IsSimplyConnected Λ ∧ (∀ x ∈ Λ, x 1 ≠ 0 ∧ x 2 ≠ 0) ∧
        ContDiffOn ℝ 1 V Λ ∧ IsCylLayeredPotentialFieldOn α V Λ ∧
        ∀ x ∈ Λ, x 2 * V x 1 = x 1 * V x 2 := by
  refine ⟨fun ⟨hα, hopen, hsc, hnz, hcd, hcr, hmer⟩ ↦ ?_,
      fun ⟨hα, hopen, hsc, hnz, hcd, hcyl, hmer⟩ ↦ ?_⟩ <;>
    have hρ : ∀ x ∈ Λ, 0 < cylRho x := fun x hx ↦ (cylRho_pos_iff x).mpr (Or.inl (hnz x hx).1)
  · exact ⟨hα, hopen, hsc, hnz, hcd,
      (isCylLayeredPotentialFieldOn_iff_isAxialCRTripleOn_conjField3 α hρ).mpr hcr, hmer⟩
  · exact ⟨hα, hopen, hsc, hnz, hcd,
      (isCylLayeredPotentialFieldOn_iff_isAxialCRTripleOn_conjField3 α hρ).mp hcyl, hmer⟩

/-- Off the $x_0$-axis, any $C^1$ meridian pair `(V₀, VRho)` on open `U` lifts to a $C^1$ 3D
meridional vector field `meridionalField3 V₀ VRho` on `Λ`. -/
theorem contDiffOn_meridionalField3 {V₀ VRho : Vec2 → ℝ} {U : Set Vec2} {Λ : Set Vec3}
    (hρ : ∀ x ∈ Λ, 0 < cylRho x)
    (hU : IsOpen U) (hmem : ∀ x ∈ Λ, vec2 (x 0) (cylRho x) ∈ U)
    (hV₀ : ContDiffOn ℝ 1 V₀ U) (hVRho : ContDiffOn ℝ 1 VRho U) :
    ContDiffOn ℝ 1 (meridionalField3 V₀ VRho) Λ := fun x hx ↦ by
  have hρx : 0 < cylRho x := hρ x hx
  have hρ_cd : ContDiffAt ℝ 1 cylRho x := contDiffAt_cylRho_pos hρx
  have hm_cd : ContDiffAt ℝ 1 meridianMap x :=
    (vec2PairCLM.contDiff.contDiffAt.comp x
      ((coord3CLM 0).contDiff.contDiffAt.prodMk hρ_cd)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hUm : U ∈ 𝓝 (meridianMap x) := hU.mem_nhds (hmem x hx)
  have hv0_cd : ContDiffAt ℝ 1 (fun y : Vec3 ↦ V₀ (vec2 (y 0) (cylRho y))) x :=
    (hV₀.contDiffAt hUm).comp x hm_cd
  have hvr_cd : ContDiffAt ℝ 1 (fun y : Vec3 ↦ VRho (vec2 (y 0) (cylRho y))) x :=
    (hVRho.contDiffAt hUm).comp x hm_cd
  have hc1_cd : ContDiffAt ℝ 1
      (fun y : Vec3 ↦ y 1 / cylRho y * VRho (vec2 (y 0) (cylRho y))) x :=
    (((coord3CLM 1).contDiff.contDiffAt.div hρ_cd hρx.ne').mul hvr_cd)
  have hc2_cd : ContDiffAt ℝ 1
      (fun y : Vec3 ↦ y 2 / cylRho y * VRho (vec2 (y 0) (cylRho y))) x :=
    (((coord3CLM 2).contDiff.contDiffAt.div hρ_cd hρx.ne').mul hvr_cd)
  exact (contDiffAt_vec3 hv0_cd hc1_cd hc2_cd).contDiffWithinAt

/-- Lifting theorem: any $C^1$ solution `(V₀, VRho)` of `IsMeridionalVelocityPairOn α V₀ VRho U`
lifts to an $\alpha$-meridional mapping of the second kind `meridionalField3 V₀ VRho` on `Λ`. -/
theorem isAlphaMeridionalSecondKind_meridionalField3 {α : ℝ} {V₀ VRho : Vec2 → ℝ}
    {U : Set Vec2} {Λ : Set Vec3} (hα : α ≠ 0) (hopen : IsOpen Λ)
    (hsc : IsSimplyConnected Λ) (h_nz : ∀ x ∈ Λ, x 1 ≠ 0 ∧ x 2 ≠ 0)
    (hU : IsOpen U) (hU_pos : ∀ p ∈ U, 0 < p 1) (hmem : ∀ x ∈ Λ, vec2 (x 0) (cylRho x) ∈ U)
    (hV₀ : ContDiffOn ℝ 1 V₀ U) (hVRho : ContDiffOn ℝ 1 VRho U)
    (hPair : IsMeridionalVelocityPairOn α V₀ VRho U) :
    IsAlphaMeridionalSecondKind α (meridionalField3 V₀ VRho) Λ := by
  have hρ : ∀ x ∈ Λ, 0 < cylRho x := fun x hx ↦ (cylRho_pos_iff x).mpr (Or.inl (h_nz x hx).1)
  have hcd : ContDiffOn ℝ 1 (meridionalField3 V₀ VRho) Λ :=
    contDiffOn_meridionalField3 hρ hU hmem hV₀ hVRho
  have hCyl_all : IsCylLayeredPotentialFieldOn α (meridionalField3 V₀ VRho)
      {x : Vec3 | vec2 (x 0) (cylRho x) ∈ U} :=
    (meridionalField3_isCylLayered_and_jacobian hU hU_pos hV₀ hVRho).1.mpr hPair
  have hCyl : IsCylLayeredPotentialFieldOn α (meridionalField3 V₀ VRho) Λ :=
    fun x hx ↦ hCyl_all x (hmem x hx)
  exact (isAlphaMeridionalSecondKind_iff_isCylLayeredPotentialFieldOn α
    (meridionalField3 V₀ VRho) Λ).mpr
      ⟨hα, hopen, hsc, h_nz, hcd, hCyl, fun x _ ↦ by simp [meridionalField3]; ring⟩

/-- For a $C^1$ lifted field `meridionalField3 V₀ VRho` satisfying `IsAlphaMeridionalSecondKind`,
its Jacobian matrix coincides with `meridionalJacobianMatrix`. -/
theorem isAlphaMeridionalSecondKind_meridionalField3_jacobian {α : ℝ} {V₀ VRho : Vec2 → ℝ}
    {U : Set Vec2} (hU : IsOpen U) (hU_pos : ∀ p ∈ U, 0 < p 1)
    (hV₀ : ContDiffOn ℝ 1 V₀ U) (hVRho : ContDiffOn ℝ 1 VRho U)
    (hPair : IsMeridionalVelocityPairOn α V₀ VRho U) {x : Vec3}
    (hx : vec2 (x 0) (cylRho x) ∈ U) :
    jacobianMatrix (meridionalField3 V₀ VRho) x =
      meridionalJacobianMatrix α (x 1) (x 2) (VRho (vec2 (x 0) (cylRho x)))
        (partialDeriv 0 VRho (vec2 (x 0) (cylRho x)))
        (partialDeriv 1 VRho (vec2 (x 0) (cylRho x))) :=
  (meridionalField3_isCylLayered_and_jacobian hU hU_pos hV₀ hVRho).2 x hx hPair

/-- Harmonic meridional mapping of the first kind ($u = u_0 + i u_1 + j u_2$ solving $(R)$,
Definition 25, `Bryukhov-arXiv-15Sep26-3D.tex:1455-1463`). -/
@[expose] def IsHarmonicMeridionalFirstKind (u : Vec3 → Vec3) (Λ : Set Vec3) : Prop :=
  IsOpen Λ ∧ IsSimplyConnected Λ ∧ (∀ x ∈ Λ, x 1 ≠ 0 ∧ x 2 ≠ 0) ∧
    ContDiffOn ℝ 1 u Λ ∧ IsMonogenicTripleOn u Λ ∧ ∀ x ∈ Λ, x 2 * u x 1 = x 1 * u x 2

/-- Harmonic meridional mapping of the second kind ($\overline{u} = u_0 - i u_1 - j u_2$ where
$u$ solves $(R)$, equivalently Riesz potential meridional field $\vec V$; Definition 25,
`Bryukhov-arXiv-15Sep26-3D.tex:1455-1463`). -/
@[expose] def IsHarmonicMeridionalSecondKind (V : Vec3 → Vec3) (Λ : Set Vec3) : Prop :=
  IsOpen Λ ∧ IsSimplyConnected Λ ∧ (∀ x ∈ Λ, x 1 ≠ 0 ∧ x 2 ≠ 0) ∧
    ContDiffOn ℝ 1 V Λ ∧ IsMonogenicTripleOn (conjField3 V) Λ ∧
    ∀ x ∈ Λ, x 2 * V x 1 = x 1 * V x 2

/-- Equivalence between `IsHarmonicMeridionalSecondKind V Λ` and
`IsHarmonicMeridionalFirstKind (conjField3 V) Λ`. -/
theorem isHarmonicMeridionalSecondKind_iff_firstKind_conjField3 (V : Vec3 → Vec3)
    (Λ : Set Vec3) :
    IsHarmonicMeridionalSecondKind V Λ ↔ IsHarmonicMeridionalFirstKind (conjField3 V) Λ := by
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr contDiffOn_conjField3_iff.symm <|
      and_congr_right fun _ ↦ forall₂_congr fun x _ ↦ ?_
  simp only [conjField3_apply_one, conjField3_apply_two]
  constructor <;> intro h <;> linarith

/-- Equivalence between `IsHarmonicMeridionalSecondKind V Λ` and $C^1$ Riesz meridional fields on
$\Lambda$. -/
theorem isHarmonicMeridionalSecondKind_iff_isRieszFieldOn (V : Vec3 → Vec3) (Λ : Set Vec3) :
    IsHarmonicMeridionalSecondKind V Λ ↔
      IsOpen Λ ∧ IsSimplyConnected Λ ∧ (∀ x ∈ Λ, x 1 ≠ 0 ∧ x 2 ≠ 0) ∧
        ContDiffOn ℝ 1 V Λ ∧ IsRieszFieldOn V Λ ∧ ∀ x ∈ Λ, x 2 * V x 1 = x 1 * V x 2 := by
  simp only [IsHarmonicMeridionalSecondKind, isRieszFieldOn_iff_isMonogenicTripleOn_conjField3]

/-- At $\alpha = 0$, the Vekua meridional system reduces to
$\rho (\partial_0 u_0 - \partial_\rho u_\rho) - u_\rho = 0$ and
$\partial_\rho u_0 = -\partial_0 u_\rho$ (`Bryukhov-arXiv-15Sep26-3D.tex:1466-1473`). -/
theorem isVekuaMeridionalPairOn_zero_iff (u₀ uRho : Vec2 → ℝ) (U : Set Vec2) :
    IsVekuaMeridionalPairOn 0 u₀ uRho U ↔
      ∀ p ∈ U,
        p 1 * (partialDeriv 0 u₀ p - partialDeriv 1 uRho p) - uRho p = 0 ∧
          partialDeriv 1 u₀ p = -partialDeriv 0 uRho p := by
  refine forall₂_congr fun p _ ↦ ?_
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, h2⟩

/-- At $\alpha = 0$, the velocity meridional system reduces to
$\rho (\partial_0 V_0 + \partial_\rho V_\rho) + V_\rho = 0$ and
$\partial_\rho V_0 = \partial_0 V_\rho$ (`Bryukhov-arXiv-15Sep26-3D.tex:1475-1481`). -/
theorem isMeridionalVelocityPairOn_zero_iff (V₀ VRho : Vec2 → ℝ) (U : Set Vec2) :
    IsMeridionalVelocityPairOn 0 V₀ VRho U ↔
      ∀ p ∈ U,
        p 1 * (partialDeriv 0 V₀ p + partialDeriv 1 VRho p) + VRho p = 0 ∧
          partialDeriv 1 V₀ p = partialDeriv 0 VRho p := by
  refine forall₂_congr fun p _ ↦ ?_
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, h2⟩

/-- Incomplete cubic characteristic equation for the $\alpha = 0$ meridional Jacobian matrix
(`characteristic-0`, `Bryukhov-arXiv-15Sep26-3D.tex:1541-1549`): trace vanishes and the
$\lambda^2$ term drops out. -/
theorem meridionalJacobianMatrix_zero_charpoly {x₁ x₂ vr d₀vr d₁vr : ℝ}
    (hρ : 0 < x₁ ^ 2 + x₂ ^ 2) :
    let ρ : ℝ := Real.sqrt (x₁ ^ 2 + x₂ ^ 2)
    (meridionalJacobianMatrix 0 x₁ x₂ vr d₀vr d₁vr).charpoly =
      X ^ 3 - C (d₀vr ^ 2 + d₁vr ^ 2 + (vr / ρ) * (d₁vr + vr / ρ)) * X +
        C ((vr / ρ) * (d₀vr ^ 2 + d₁vr ^ 2 + (vr / ρ) * d₁vr)) := by
  rw [meridionalJacobianMatrix_charpoly hρ]
  simp only [zero_mul, map_zero, sub_zero, zero_sub]
  ring_nf

/-- Eigenvalues and degenerate-point criterion for $\alpha = 0$ meridional Jacobian matrices
(`Bryukhov-arXiv-15Sep26-3D.tex:1551-1561`). -/
theorem meridionalJacobianMatrix_zero_roots_and_det {x₁ x₂ vr d₀vr d₁vr : ℝ}
    (hρ : 0 < x₁ ^ 2 + x₂ ^ 2) :
    let ρ : ℝ := Real.sqrt (x₁ ^ 2 + x₂ ^ 2)
    let l0 := vr / ρ
    let r := Real.sqrt ((vr / (2 * ρ)) ^ 2 + (vr / ρ) * d₁vr + d₀vr ^ 2 + d₁vr ^ 2)
    (meridionalJacobianMatrix 0 x₁ x₂ vr d₀vr d₁vr).charpoly.roots =
        {l0, -(vr / (2 * ρ)) + r, -(vr / (2 * ρ)) - r} ∧
      ((meridionalJacobianMatrix 0 x₁ x₂ vr d₀vr d₁vr).det = 0 ↔
        vr = 0 ∨ d₀vr ^ 2 + d₁vr ^ 2 + (vr / ρ) * d₁vr = 0) := by
  intro ρ l0 r
  have h := meridionalJacobianMatrix_charpoly_roots (α := 0) (x₁ := x₁) (x₂ := x₂)
    (vr := vr) (d₀vr := d₀vr) (d₁vr := d₁vr) hρ
  have hd : meridionalDiscriminant 0 x₁ x₂ vr d₀vr d₁vr =
      (vr / (2 * ρ)) ^ 2 + (vr / ρ) * d₁vr + d₀vr ^ 2 + d₁vr ^ 2 := by
    simp only [meridionalDiscriminant, ρ]; ring
  have hl1 : meridionalEig1 0 x₁ x₂ vr d₀vr d₁vr = -(vr / (2 * ρ)) + r := by
    simp only [meridionalEig1, hd, r, ρ]; ring
  have hl2 : meridionalEig2 0 x₁ x₂ vr d₀vr d₁vr = -(vr / (2 * ρ)) - r := by
    simp only [meridionalEig2, hd, r, ρ]; ring
  have hdet := meridionalJacobianMatrix_det_eq_zero_iff (α := 0) (x₁ := x₁) (x₂ := x₂)
    (vr := vr) (d₀vr := d₀vr) (d₁vr := d₁vr) hρ
  refine ⟨by rw [h.2.1, show meridionalEig0 x₁ x₂ vr = l0 from rfl, hl1, hl2], ?_⟩
  dsimp only [ρ] at hdet ⊢; rw [hdet]; ring_nf

/-- Principal scalar invariants of the $\alpha = 0$ meridional Jacobian matrix (`VG tensor-merid-0`,
`Bryukhov-arXiv-15Sep26-3D.tex:1515-1525`; note line 1504 prints $E_\rho$ for $V_\rho$):
$I = 0$, $II = -((\partial_{x_0} V_\rho)^2 + (\partial_\rho V_\rho)^2) - (V_\rho/\rho)
\partial_\rho V_\rho - (V_\rho/\rho)^2$, and $III = -(V_\rho/\rho)((\partial_{x_0} V_\rho)^2 +
(\partial_\rho V_\rho)^2 + (V_\rho/\rho)\partial_\rho V_\rho)$. -/
theorem meridionalJacobianMatrix_zero_invariants {x₁ x₂ vr d₀vr d₁vr : ℝ}
    (hρ : 0 < x₁ ^ 2 + x₂ ^ 2) :
    let ρ : ℝ := Real.sqrt (x₁ ^ 2 + x₂ ^ 2)
    let M := meridionalJacobianMatrix 0 x₁ x₂ vr d₀vr d₁vr
    invariantI M = 0 ∧
      invariantII M = -(d₀vr ^ 2 + d₁vr ^ 2) - (vr / ρ) * d₁vr - (vr / ρ) ^ 2 ∧
      invariantIII M = -(vr / ρ) * (d₀vr ^ 2 + d₁vr ^ 2 + (vr / ρ) * d₁vr) := by
  intro ρ M
  have hcp := charpoly_fin_three_eq_invariants M
  rw [meridionalJacobianMatrix_zero_charpoly hρ] at hcp
  have hc2 := congr_arg (fun p : ℝ[X] ↦ p.coeff 2) hcp
  have hc1 := congr_arg (fun p : ℝ[X] ↦ p.coeff 1) hcp
  have hc0 := congr_arg (fun p : ℝ[X] ↦ p.coeff 0) hcp
  simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C] at hc2 hc1 hc0
  norm_num at hc2 hc1 hc0
  exact ⟨by linarith, by dsimp only [ρ]; linarith, by dsimp only [ρ]; linarith⟩

/-- Sharp sign characterization for the third principal invariant of the $\alpha = 0$ meridional
Jacobian matrix (`Bryukhov-arXiv-15Sep26-3D.tex:1528-1539`): $III_{\mathbf{J}(\vec V)} < 0$
iff either $V_\rho > 0$ and $(\partial_{x_0} V_\rho)^2 + (\partial_\rho V_\rho)^2 +
(V_\rho/\rho)\partial_\rho V_\rho > 0$, or $V_\rho < 0$ and
$(\partial_{x_0} V_\rho)^2 + (\partial_\rho V_\rho)^2 + (V_\rho/\rho)\partial_\rho V_\rho < 0$.
-/
theorem meridionalJacobianMatrix_zero_invariantIII_lt_zero_iff {x₁ x₂ vr d₀vr d₁vr : ℝ}
    (hρ : 0 < x₁ ^ 2 + x₂ ^ 2) :
    let ρ : ℝ := Real.sqrt (x₁ ^ 2 + x₂ ^ 2)
    invariantIII (meridionalJacobianMatrix 0 x₁ x₂ vr d₀vr d₁vr) < 0 ↔
      (0 < vr ∧ 0 < d₀vr ^ 2 + d₁vr ^ 2 + (vr / ρ) * d₁vr) ∨
        (vr < 0 ∧ d₀vr ^ 2 + d₁vr ^ 2 + (vr / ρ) * d₁vr < 0) := by
  intro ρ
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr hρ
  have hdiv_neg : vr / ρ < 0 ↔ vr < 0 :=
    ⟨fun h ↦ by
        have hm : vr / ρ * ρ < 0 := mul_neg_of_neg_of_pos h hρ_pos
        rwa [div_mul_cancel₀ _ hρ_pos.ne'] at hm,
      fun h ↦ div_neg_of_neg_of_pos h hρ_pos⟩
  rw [(meridionalJacobianMatrix_zero_invariants hρ).2.2]
  dsimp only [ρ]
  rw [neg_mul, neg_lt_zero, mul_pos_iff, div_pos_iff_of_pos_right hρ_pos, hdiv_neg]

/-- Principal invariants and $III < 0$ sign characterization for a lifted $\alpha = 0$ meridional
field `meridionalField3 V₀ VRho` (`Bryukhov-arXiv-15Sep26-3D.tex:1515-1539`): at any $x$ whose
meridian projection lies in $U \subseteq \{\rho > 0\}$, `invariantI (jacobianMatrix V x) =
div3 V x = 0`, `invariantII` and `invariantIII` match the $\alpha = 0$ formulas, and
`invariantIII < 0` iff either sign pair holds. -/
theorem meridionalField3_zero_invariants {V₀ VRho : Vec2 → ℝ} {U : Set Vec2}
    (hU : IsOpen U) (hU_pos : ∀ p ∈ U, 0 < p 1)
    (hV₀ : ContDiffOn ℝ 1 V₀ U) (hVRho : ContDiffOn ℝ 1 VRho U)
    (hPair : IsMeridionalVelocityPairOn 0 V₀ VRho U) {x : Vec3}
    (hx : vec2 (x 0) (cylRho x) ∈ U) :
    let V := meridionalField3 V₀ VRho
    let p := vec2 (x 0) (cylRho x)
    let ρ := cylRho x
    let vr := VRho p
    let d₀vr := partialDeriv 0 VRho p
    let d₁vr := partialDeriv 1 VRho p
    invariantI (jacobianMatrix V x) = div3 V x ∧
      div3 V x = 0 ∧
      invariantI (jacobianMatrix V x) = 0 ∧
      invariantII (jacobianMatrix V x) = -(d₀vr ^ 2 + d₁vr ^ 2) - (vr / ρ) * d₁vr - (vr / ρ) ^ 2 ∧
      invariantIII (jacobianMatrix V x) = -(vr / ρ) * (d₀vr ^ 2 + d₁vr ^ 2 + (vr / ρ) * d₁vr) ∧
      (invariantIII (jacobianMatrix V x) < 0 ↔
        (0 < vr ∧ 0 < d₀vr ^ 2 + d₁vr ^ 2 + (vr / ρ) * d₁vr) ∨
          (vr < 0 ∧ d₀vr ^ 2 + d₁vr ^ 2 + (vr / ρ) * d₁vr < 0)) := by
  intro V p ρ vr d₀vr d₁vr
  have hρ_pos : 0 < ρ := hU_pos p hx
  have hρ_sq_pos : 0 < x 1 ^ 2 + x 2 ^ 2 := by rw [← cylRho_sq]; exact sq_pos_of_pos hρ_pos
  have hdiv_trace : invariantI (jacobianMatrix V x) = div3 V x := by
    rw [invariantI_eq_add_diag, div3_def]; rfl
  have hjac : jacobianMatrix V x = meridionalJacobianMatrix 0 (x 1) (x 2) vr d₀vr d₁vr :=
    (meridionalField3_isCylLayered_and_jacobian hU hU_pos hV₀ hVRho).2 x hx hPair
  have hinv := meridionalJacobianMatrix_zero_invariants (x₁ := x 1) (x₂ := x 2)
    (vr := vr) (d₀vr := d₀vr) (d₁vr := d₁vr) hρ_sq_pos
  have hIII := meridionalJacobianMatrix_zero_invariantIII_lt_zero_iff (x₁ := x 1) (x₂ := x 2)
    (vr := vr) (d₀vr := d₀vr) (d₁vr := d₁vr) hρ_sq_pos
  have hI0 : invariantI (jacobianMatrix V x) = 0 := by rw [hjac]; exact hinv.1
  refine ⟨hdiv_trace, hdiv_trace.symm.trans hI0, hI0, ?_, ?_, ?_⟩
  · rw [hjac]; exact hinv.2.1
  · rw [hjac]; exact hinv.2.2
  · rw [hjac]; exact hIII

/-- Harmonic potential gradients with $x_2 \partial_1 h = x_1 \partial_2 h$ yield harmonic
meridional mappings of the second kind on simply connected open domains off the coordinate axes.
-/
theorem isHarmonicMeridionalSecondKind_of_harmonic_potential {h : Vec3 → ℝ} {Λ : Set Vec3}
    (hopen : IsOpen Λ) (hsc : IsSimplyConnected Λ) (hnz : ∀ x ∈ Λ, x 1 ≠ 0 ∧ x 2 ≠ 0)
    (hh : ContDiffOn ℝ 2 h Λ) (hlap : ∀ x ∈ Λ, (Δ h) x = 0)
    (hmer : IsMeridionalPotentialOn h Λ) :
    IsHarmonicMeridionalSecondKind (gradient h) Λ := by
  rw [isHarmonicMeridionalSecondKind_iff_isRieszFieldOn]
  have hgrad_cd : ContDiffOn ℝ 1 (gradient h) Λ := fun x hx ↦
    ((hh.contDiffAt (hopen.mem_nhds hx)).gradient_right (by norm_num)).contDiffWithinAt
  refine ⟨hopen, hsc, hnz, hgrad_cd, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hcx := hh.contDiffAt (hopen.mem_nhds hx)
    exact ⟨(div3_gradient_eq_laplacian hcx).trans (hlap x hx), curl3_gradient_eq_zero hcx⟩
  · simpa [gradient_apply_eq_partialDeriv] using sub_eq_zero.mp (hmer x hx)

/-- Global potential and zero-set coincidence for harmonic meridional mappings of the second kind
(`Bryukhov-arXiv-15Sep26-3D.tex:1563-1570`): every `IsHarmonicMeridionalSecondKind V Λ` admits a
$C^2$ harmonic scalar potential `h` on `Λ` with `∇h = V`, `Δh = 0`, `x₂ ∂₁ h = x₁ ∂₂ h`, and
`equilibriaSetOn V Λ = equilibriaSetOn (gradient h) Λ`. -/
theorem exists_harmonic_potential_of_isHarmonicMeridionalSecondKind
    {V : Vec3 → Vec3} {Λ : Set Vec3} (hV : IsHarmonicMeridionalSecondKind V Λ) :
    ∃ h : Vec3 → ℝ,
      ContDiffOn ℝ 2 h Λ ∧
      (∀ x ∈ Λ, gradient h x = V x) ∧
      (∀ x ∈ Λ, (Laplacian.laplacian h) x = 0) ∧
      IsMeridionalPotentialOn h Λ ∧
      equilibriaSetOn V Λ = equilibriaSetOn (gradient h) Λ := by
  obtain ⟨hopen, hsc, _, hcd, hriesz, hmer⟩ :=
    (isHarmonicMeridionalSecondKind_iff_isRieszFieldOn V Λ).mp hV
  obtain ⟨h, hh, hgrad⟩ :=
    exists_potential_of_curl3_eq_zero hopen hsc hcd fun x hx ↦ (hriesz x hx).2
  have hlap : ∀ x ∈ Λ, (Laplacian.laplacian h) x = 0 := fun x hx ↦ by
    have hcx : ContDiffAt ℝ 2 h x := hh.contDiffAt (hopen.mem_nhds hx)
    rw [← div3_gradient_eq_laplacian hcx, div3_def]
    have hp : ∀ i : Fin 3,
        partialDeriv i (fun y ↦ gradient h y i) x = partialDeriv i (fun y ↦ V y i) x :=
      fun i ↦ partialDeriv_congr_nhds i <|
        Filter.Eventually.mono (hopen.mem_nhds hx) fun y hy ↦
          congr_arg (fun v : Vec3 ↦ v i) (hgrad y hy)
    rw [hp 0, hp 1, hp 2, ← div3_def]
    exact (hriesz x hx).1
  have hmer_h : IsMeridionalPotentialOn h Λ := fun x hx ↦ by
    rw [← gradient_apply_eq_partialDeriv, ← gradient_apply_eq_partialDeriv, hgrad x hx]
    exact sub_eq_zero.mpr (hmer x hx)
  have heq : equilibriaSetOn V Λ = equilibriaSetOn (gradient h) Λ := by
    ext x
    simp only [mem_equilibriaSetOn_iff]
    exact and_congr_right fun hx ↦ by rw [hgrad x hx, eq_comm]
  exact ⟨h, hh, hgrad, hlap, hmer_h, heq⟩

/-- Global potential representation for $\alpha$-meridional mappings of the second kind
(Definition 24 and Remark 12, `Bryukhov-arXiv-15Sep26-3D.tex:1434-1451`): every
`IsAlphaMeridionalSecondKind α V Λ` admits a $C^2$ potential `h` on `Λ` satisfying `∇h = V`,
`IsAxialHyperbolicPotentialOn α h Λ`, and `IsMeridionalPotentialOn h Λ`. -/
theorem exists_potential_of_isAlphaMeridionalSecondKind
    {α : ℝ} {V : Vec3 → Vec3} {Λ : Set Vec3} (hV : IsAlphaMeridionalSecondKind α V Λ) :
    ∃ h : Vec3 → ℝ,
      ContDiffOn ℝ 2 h Λ ∧
      (∀ x ∈ Λ, gradient h x = V x) ∧
      IsAxialHyperbolicPotentialOn α h Λ ∧
      IsMeridionalPotentialOn h Λ := by
  obtain ⟨_, hopen, hsc, hnz, hcd, hcyl, hmer⟩ :=
    (isAlphaMeridionalSecondKind_iff_isCylLayeredPotentialFieldOn α V Λ).mp hV
  have hρ : ∀ x ∈ Λ, 0 < cylRho x := fun x hx ↦ (cylRho_pos_iff x).mpr (Or.inl (hnz x hx).1)
  have hW : IsWeightedPotentialFieldOn (cylDensity α) V Λ :=
    (isWeightedPotentialFieldOn_cylDensity_iff α hopen hρ hcd).mpr hcyl
  obtain ⟨h, hh, hgrad, hcont⟩ :=
    (isWeightedPotentialFieldOn_iff_exists_continuityPotential_of_simplyConnected
      hopen hsc hcd).mp hW
  have hpde : IsAxialHyperbolicPotentialOn α h Λ :=
    (isContinuityPotentialOn_cylDensity_iff α hopen hρ hh).mp hcont
  have hmer_h : IsMeridionalPotentialOn h Λ := fun x hx ↦ by
    rw [← gradient_apply_eq_partialDeriv, ← gradient_apply_eq_partialDeriv, hgrad x hx]
    exact sub_eq_zero.mpr (hmer x hx)
  exact ⟨h, hh, hgrad, hpde, hmer_h⟩

/-- Reduced-quaternion $\alpha$-meridional function of the first kind ($u_0 + i u_1 + j u_2$). -/
@[expose] def IsAlphaMeridionalFuncFirstKind (α : ℝ) (u : Vec3 → Quaternion ℝ) (Λ : Set Vec3) :
    Prop :=
  (∀ x ∈ Λ, (u x).imK = 0) ∧
    IsAlphaMeridionalFirstKind α (fun x ↦ vec3OfQuat (u x)) Λ

/-- Reduced-quaternion $\alpha$-meridional function of the second kind ($\overline{u} = u_0 - i u_1
- j u_2$). -/
@[expose] def IsAlphaMeridionalFuncSecondKind (α : ℝ) (V : Vec3 → Quaternion ℝ) (Λ : Set Vec3) :
    Prop :=
  (∀ x ∈ Λ, (V x).imK = 0) ∧
    IsAlphaMeridionalSecondKind α (fun x ↦ vec3OfQuat (V x)) Λ

/-- Every $\alpha$-meridional function of the first kind is a reduced quaternion-valued
$C^1$-function on $\Lambda$. -/
theorem isReducedQuatC1On_of_isAlphaMeridionalFuncFirstKind {α : ℝ} {u : Vec3 → Quaternion ℝ}
    {Λ : Set Vec3} (h : IsAlphaMeridionalFuncFirstKind α u Λ) : IsReducedQuatC1On u Λ := by
  obtain ⟨himK, _, hopen, _, _, hcd, _, _⟩ := h
  exact (isReducedQuatC1On_iff_exists_vec3 u Λ).mpr
    ⟨hopen, fun x ↦ vec3OfQuat (u x), hcd, fun x hx ↦ (reducedQuat_vec3OfQuat (himK x hx)).symm⟩

/-- Every $\alpha$-meridional function of the second kind is a reduced quaternion-valued
$C^1$-function on $\Lambda$. -/
theorem isReducedQuatC1On_of_isAlphaMeridionalFuncSecondKind {α : ℝ} {V : Vec3 → Quaternion ℝ}
    {Λ : Set Vec3} (h : IsAlphaMeridionalFuncSecondKind α V Λ) : IsReducedQuatC1On V Λ := by
  obtain ⟨himK, _, hopen, _, _, hcd, _, _⟩ := h
  exact (isReducedQuatC1On_iff_exists_vec3 V Λ).mpr
    ⟨hopen, fun x ↦ vec3OfQuat (V x), hcd, fun x hx ↦ (reducedQuat_vec3OfQuat (himK x hx)).symm⟩

/-- The zero sets in $\Lambda$ of an $\alpha$-meridional function of the second kind coincide with
the zero sets of the corresponding 3D potential meridional field. -/
theorem zeroSet_isAlphaMeridionalFuncSecondKind_eq {V : Vec3 → Quaternion ℝ} {Λ : Set Vec3}
    (himK : ∀ x ∈ Λ, (V x).imK = 0) :
    {x ∈ Λ | V x = 0} = equilibriaSetOn (fun x ↦ vec3OfQuat (V x)) Λ := by
  ext x
  simp only [mem_ofPred_eq, mem_equilibriaSetOn_iff]
  refine and_congr_right fun hx ↦ ⟨fun h0 ↦ by apply ext_vec3 <;> simp [h0], fun h0 ↦ ?_⟩
  have h0' : reducedQuat (vec3OfQuat (V x)) = reducedQuat 0 := by rw [h0]
  rw [reducedQuat_vec3OfQuat (himK x hx)] at h0'
  rw [h0']; ext <;> simp [reducedQuat_def]

/-- Equivalence between `IsAlphaMeridionalFuncSecondKind α V Λ` and
`IsAlphaMeridionalFuncFirstKind α (fun x ↦ star (V x)) Λ`. -/
theorem isAlphaMeridionalFuncSecondKind_iff_firstKind_star (α : ℝ)
    (V : Vec3 → Quaternion ℝ) (Λ : Set Vec3) :
    IsAlphaMeridionalFuncSecondKind α V Λ ↔
      IsAlphaMeridionalFuncFirstKind α (fun x ↦ star (V x)) Λ := by
  have himK : (∀ x ∈ Λ, (V x).imK = 0) ↔ ∀ x ∈ Λ, (star (V x)).imK = 0 :=
    forall₂_congr fun _ _ ↦ by simp
  have hvec : (fun x ↦ vec3OfQuat (star (V x))) = conjField3 (fun x ↦ vec3OfQuat (V x)) := by
    funext x; apply ext_vec3 <;> simp
  rw [IsAlphaMeridionalFuncSecondKind, IsAlphaMeridionalFuncFirstKind, hvec,
    isAlphaMeridionalSecondKind_iff_firstKind_conjField3, himK]

/-- A reduced-quaternion-valued lift `fun x ↦ reducedQuat (u x)` satisfies
`IsAlphaMeridionalFuncFirstKind α _ Λ` iff `u` satisfies `IsAlphaMeridionalFirstKind α u Λ`. -/
theorem isAlphaMeridionalFuncFirstKind_reducedQuat_iff (α : ℝ) (u : Vec3 → Vec3)
    (Λ : Set Vec3) :
    IsAlphaMeridionalFuncFirstKind α (fun x ↦ reducedQuat (u x)) Λ ↔
      IsAlphaMeridionalFirstKind α u Λ := by
  simp [IsAlphaMeridionalFuncFirstKind]

/-- A reduced-quaternion-valued lift `fun x ↦ reducedQuat (V x)` satisfies
`IsAlphaMeridionalFuncSecondKind α _ Λ` iff `V` satisfies `IsAlphaMeridionalSecondKind α V Λ`. -/
theorem isAlphaMeridionalFuncSecondKind_reducedQuat_iff (α : ℝ) (V : Vec3 → Vec3)
    (Λ : Set Vec3) :
    IsAlphaMeridionalFuncSecondKind α (fun x ↦ reducedQuat (V x)) Λ ↔
      IsAlphaMeridionalSecondKind α V Λ := by
  simp [IsAlphaMeridionalFuncSecondKind]

/-- Non-vacuity witness for `IsAlphaMeridionalFuncFirstKind`, `IsAlphaMeridionalFuncSecondKind`,
`IsAlphaMeridionalFirstKind`, and `IsAlphaMeridionalSecondKind` (`Bryukhov-arXiv-15Sep26-3D.tex:
299-303, 1434-1442`): on `Λ = {x : Vec3 | 0 < x 1 ∧ 0 < x 2}` with `α = 2`, the nontrivial reduced
quaternion field `V(x) = 2 i x₁ + 2 j x₂` satisfies `IsAlphaMeridionalFuncSecondKind 2 V Λ`,
and `fun x ↦ star (V x)` satisfies `IsAlphaMeridionalFuncFirstKind 2 _ Λ`. -/
theorem exists_isAlphaMeridionalFuncFirstKind_and_secondKind :
    ∃ (α : ℝ) (V : Vec3 → Quaternion ℝ) (Λ : Set Vec3),
      (∃ x ∈ Λ, V x ≠ 0) ∧
      IsAlphaMeridionalFuncSecondKind α V Λ ∧
      IsAlphaMeridionalFuncFirstKind α (fun x ↦ star (V x)) Λ := by
  let Λ : Set Vec3 := {x : Vec3 | 0 < x 1 ∧ 0 < x 2}
  let U : Set Vec2 := {p : Vec2 | 0 < p 1}
  let V₀ : Vec2 → ℝ := fun _ ↦ 0
  let VRho : Vec2 → ℝ := fun p ↦ 2 * p 1
  let V : Vec3 → Quaternion ℝ := fun x ↦ reducedQuat (meridionalField3 V₀ VRho x)
  have hΛ_open : IsOpen Λ :=
    (isOpen_lt continuous_const (coord3CLM 1).continuous).inter
      (isOpen_lt continuous_const (coord3CLM 2).continuous)
  have hΛ_conv : Convex ℝ Λ := fun x hx y hy a b ha hb hab ↦ by
    have hpos : ∀ s t : ℝ, 0 < s → 0 < t → 0 < a * s + b * t := fun s t hs ht ↦ by
      rcases ha.eq_or_lt with rfl | ha'
      · have hb1 : b = 1 := by linarith
        simpa [hb1] using ht
      · exact add_pos_of_pos_of_nonneg (mul_pos ha' hs) (mul_nonneg hb ht.le)
    exact ⟨hpos (x 1) (y 1) hx.1 hy.1, hpos (x 2) (y 2) hx.2 hy.2⟩
  have hΛ_ne : Λ.Nonempty := ⟨vec3 0 1 1, by simp [Λ]⟩
  have hΛ_sc : IsSimplyConnected Λ := by
    let : ContractibleSpace Λ := hΛ_conv.contractibleSpace hΛ_ne
    exact SimplyConnectedSpace.ofContractible Λ
  have hU_open : IsOpen U := isOpen_lt continuous_const (coordCLM (n := 2) 1).continuous
  have hV₀_cd : ContDiffOn ℝ 1 V₀ U := contDiffOn_const
  have hVRho_cd : ContDiffOn ℝ 1 VRho U :=
    (contDiff_const.mul (coordCLM (n := 2) 1).contDiff).contDiffOn
  have hVRho_fd : ∀ p : Vec2, HasFDerivAt VRho ((2 : ℝ) • coordCLM (n := 2) 1) p := fun p ↦
    (coordCLM (n := 2) 1).hasFDerivAt.const_mul 2
  have hPair : IsMeridionalVelocityPairOn 2 V₀ VRho U := fun p _ ↦ by
    have hp0 : partialDeriv 0 V₀ p = 0 := partialDeriv_const 0 0 p
    have hp1 : partialDeriv 1 V₀ p = 0 := partialDeriv_const 1 0 p
    have hr0 : partialDeriv 0 VRho p = 0 := by
      rw [partialDeriv_def, (hVRho_fd p).fderiv]
      simp [coordCLM, EuclideanSpace.proj]
    have hr1 : partialDeriv 1 VRho p = 2 := by
      rw [partialDeriv_def, (hVRho_fd p).fderiv]
      simp [coordCLM, EuclideanSpace.proj]
    rw [hp0, hp1, hr0, hr1]
    exact ⟨by ring, rfl⟩
  have hMer2 : IsAlphaMeridionalSecondKind 2 (meridionalField3 V₀ VRho) Λ :=
    isAlphaMeridionalSecondKind_meridionalField3 (by norm_num) hΛ_open hΛ_sc
      (fun _ hx ↦ ⟨hx.1.ne', hx.2.ne'⟩) hU_open (fun _ hp ↦ hp)
      (fun x hx ↦ (cylRho_pos_iff x).mpr (Or.inl hx.1.ne')) hV₀_cd hVRho_cd hPair
  have hFunc2 : IsAlphaMeridionalFuncSecondKind 2 V Λ :=
    (isAlphaMeridionalFuncSecondKind_reducedQuat_iff 2 (meridionalField3 V₀ VRho) Λ).mpr hMer2
  have hFunc1 : IsAlphaMeridionalFuncFirstKind 2 (fun x ↦ star (V x)) Λ :=
    (isAlphaMeridionalFuncSecondKind_iff_firstKind_star 2 V Λ).mp hFunc2
  have hne : V (vec3 0 1 1) ≠ 0 := fun h0 ↦ by
    have him := congrArg (fun q : Quaternion ℝ ↦ q.imI) h0
    have hρ_pos : 0 < cylRho (vec3 0 1 1) := by simp [cylRho_vec3]
    simp only [V, reducedQuat_imI, meridionalField3, vec3_apply_one, VRho, vec2_apply_one] at him
    change 1 / cylRho (vec3 0 1 1) * (2 * cylRho (vec3 0 1 1)) = 0 at him
    have him2 : (2 : ℝ) = 0 := by
      calc (2 : ℝ) = 1 / cylRho (vec3 0 1 1) * (2 * cylRho (vec3 0 1 1)) := by
            field_simp [hρ_pos.ne']
        _ = 0 := him
    norm_num at him2
  exact ⟨2, V, Λ, ⟨vec3 0 1 1, by simp [Λ], hne⟩, hFunc2, hFunc1⟩

end Papers.arxiv_2412_19536
