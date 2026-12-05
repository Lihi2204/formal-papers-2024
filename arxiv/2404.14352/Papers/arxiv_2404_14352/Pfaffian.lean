module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. J. Pan-Collantes, J. A. Alvarez-Garcia,
   "Integration of first-order ODEs by Jacobi fields", arXiv:2404.14352,
   https://arxiv.org/abs/2404.14352. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Geometry.Manifold.IntegralCurve.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.ExtDeriv
public import TauCeti.Geometry.Manifold.DifferentialForm.LocalPrimitive
public import Papers.arxiv_2404_14352.Coords
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Geometry.Manifold.Algebra.Structures
import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.MFDeriv.Opens

/-!
# First-Order ODEs, Integral Curves, Pfaffian $1$-Forms, and Integrating Factors

This module formalizes the analytic and differential-form setup of Section 2 of A. J. Pan-Collantes
and J. A. Alvarez-Garcia, *Integration of first-order ODEs by Jacobi fields* (`arXiv:2404.14352`):

* First-order ODEs $u'(x) = \phi(x, u)$ (`IsODESolutionOn`) and the equivalence between their
  solutions and graph integral curves of $A = \partial_x + \phi\partial_u$
  (`isODESolutionOn_iff_graph_integralCurve`).
* The Pfaffian $1$-form $-\phi\,dx + du$ (`pfaffianForm`), first integrals (`IsFirstIntegral`),
  global and local smooth non-vanishing integrating factors (`IsIntegratingFactor`,
  `IsLocalIntegratingFactor`), and the equivalence between ODE solutions on preconnected open
  intervals and level sets $F(x, u(x)) = C$ of primitives $dF = \mu(-\phi\,dx + du)$.

## Main declarations

* `Papers.arxiv_2404_14352.IsODESolutionOn`: solutions of $u'(x) = \phi(x, u(x))$.
* `Papers.arxiv_2404_14352.isODESolutionOn_iff_graph_integralCurve`: correspondence between ODE
  solutions and graph integral curves of $A = \partial_x + \phi\partial_u$.
* `Papers.arxiv_2404_14352.pfaffianForm`: Pfaffian $1$-form $-\phi\,dx + du$ on $U$.
* `Papers.arxiv_2404_14352.IsFirstIntegral`: smooth first integrals $A(F) = 0$.
* `Papers.arxiv_2404_14352.IsIntegratingFactor`,
  `Papers.arxiv_2404_14352.IsLocalIntegratingFactor`: global and local smooth non-vanishing
  integrating factors for $-\phi\,dx + du \equiv 0$.
* `Papers.arxiv_2404_14352.isODESolutionOn_iff_exists_const_of_mextDeriv_eq`: equivalence between
  ODE solutions on a preconnected open interval and level sets $F(x, u(x)) = C$ of a primitive
  satisfying $dF = \mu(-\phi\,dx + du)$ with $\mu \neq 0$.

## Source correspondence

* `01_original.tex`, lines 156–165: first-order ODE,
  Pfaffian equation $-\phi\,dx + du \equiv 0$, first integrals, and integrating factors.
* `01_original.tex`, lines 175–176: correspondence between integral curves of
  $A = \partial_x + \phi\partial_u$ and solutions of $u'(x) = \phi(x, u)$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_14352

open Bundle Set TopologicalSpace Manifold
open scoped ContDiff Manifold Topology

noncomputable section

/-! ### ODE solutions and integral curves of $A = \partial_x + \phi\partial_u$ -/

/-- Velocity characterization for curves $\gamma : \mathbb{R} \to U$ into an open subset
$U \subseteq \mathbb{R}^2$ from coordinate derivatives. -/
theorem hasMFDerivAt_curve_of_coords {U : Opens (ℝ × ℝ)} {γ : ℝ → U} {t a b : ℝ}
    (hx : HasDerivAt (coordX U ∘ γ) a t) (hu : HasDerivAt (coordU U ∘ γ) b t) :
    HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) γ t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (vecFieldOfCoords (fun _ ↦ a) (fun _ ↦ b) (γ t))) := by
  have hpair_eq : ((Subtype.val : U → ℝ × ℝ) ∘ γ) = fun r ↦ (coordX U (γ r), coordU U (γ r)) := by
    ext r <;> simp
  have hpair : HasDerivAt ((Subtype.val : U → ℝ × ℝ) ∘ γ) (a, b) t := by
    rw [hpair_eq]
    exact hx.prodMk hu
  have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) γ t :=
    TauCeti.Manifold.mdifferentiableAt_subtype_val_comp_iff.mp
      hpair.hasFDerivAt.hasMFDerivAt.mdifferentiableAt
  have hvel := TauCeti.Manifold.hasMFDerivAt_curveVelocity hmd
  have hx' := TauCeti.Manifold.hasDerivAt_comp_curve
    ((contMDiff_coordX U (n := ∞)).contMDiffAt.mdifferentiableAt (by simp)) hvel
  have hu' := TauCeti.Manifold.hasDerivAt_comp_curve
    ((contMDiff_coordU U (n := ∞)).contMDiffAt.mdifferentiableAt (by simp)) hvel
  rw [mvfderiv_coordX_apply] at hx'
  rw [mvfderiv_coordU_apply] at hu'
  have hveq : TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℝ × ℝ) γ t =
      vecFieldOfCoords (fun _ ↦ a) (fun _ ↦ b) (γ t) :=
    tangentSpace_ext (by simp [hx'.unique hx]) (by simp [hu'.unique hu])
  rwa [hveq] at hvel

/-- A function $u : \mathbb{R} \to \mathbb{R}$ is a solution of the first-order ODE
$u'(x) = \phi(x, u(x))$ on a subset $s \subseteq \mathbb{R}$ if its graph over $s$ lies in $U$
and `HasDerivWithinAt u (φ (x, u x)) s x` holds at every $x \in s$. -/
def IsODESolutionOn (U : Opens (ℝ × ℝ)) (φ : U → ℝ) (u : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∃ hu : ∀ x, x ∈ s → (x, u x) ∈ U,
    ∀ x (hx : x ∈ s), HasDerivWithinAt u (φ ⟨(x, u x), hu x hx⟩) s x

theorem isODESolutionOn_def (U : Opens (ℝ × ℝ)) (φ : U → ℝ) (u : ℝ → ℝ) (s : Set ℝ) :
    IsODESolutionOn U φ u s ↔
      ∃ hu : ∀ x, x ∈ s → (x, u x) ∈ U,
        ∀ x (hx : x ∈ s), HasDerivWithinAt u (φ ⟨(x, u x), hu x hx⟩) s x := by rfl

theorem isODESolutionOn_iff_of_isOpen {U : Opens (ℝ × ℝ)} {φ : U → ℝ} {u : ℝ → ℝ} {s : Set ℝ}
    (hs : IsOpen s) :
    IsODESolutionOn U φ u s ↔
      ∃ hu : ∀ x, x ∈ s → (x, u x) ∈ U,
        ∀ x (hx : x ∈ s), HasDerivAt u (φ ⟨(x, u x), hu x hx⟩) x := by
  simp only [IsODESolutionOn]
  exact exists_congr fun hu ↦ forall₂_congr fun x hx ↦
    ⟨fun h ↦ h.hasDerivAt (hs.mem_nhds hx), fun h ↦ h.hasDerivWithinAt⟩

/-- Correspondence between integral curves $\gamma : \mathbb{R} \to U$ of the associated vector
field $A = \partial_x + \phi \partial_u$ on an open set $s \subseteq \mathbb{R}$ and coordinate
ODEs $x'(t) = 1$, $u'(t) = \phi(\gamma(t))$. -/
theorem isMIntegralCurveOn_assocVecField_iff_of_isOpen {U : Opens (ℝ × ℝ)} {φ : U → ℝ}
    {γ : ℝ → U} {s : Set ℝ} (hs : IsOpen s) :
    IsMIntegralCurveOn γ (assocVecField U φ) s ↔
      ∀ t ∈ s, HasDerivAt (coordX U ∘ γ) 1 t ∧ HasDerivAt (coordU U ∘ γ) (φ (γ t)) t := by
  constructor
  · intro hγ t ht
    have hγt := (hγ t ht).hasMFDerivAt (hs.mem_nhds ht)
    have hx := TauCeti.Manifold.hasDerivAt_comp_curve
      ((contMDiff_coordX U (n := ∞)).contMDiffAt.mdifferentiableAt (by simp)) hγt
    have hu := TauCeti.Manifold.hasDerivAt_comp_curve
      ((contMDiff_coordU U (n := ∞)).contMDiffAt.mdifferentiableAt (by simp)) hγt
    rw [mvfderiv_coordX_apply, tangentCoords_assocVecField] at hx
    rw [mvfderiv_coordU_apply, tangentCoords_assocVecField] at hu
    exact ⟨hx, hu⟩
  · intro h t ht
    obtain ⟨hx, hu⟩ := h t ht
    have hmf := hasMFDerivAt_curve_of_coords hx hu
    have heq : vecFieldOfCoords (fun _ : U ↦ (1 : ℝ)) (fun _ : U ↦ φ (γ t)) (γ t) =
        assocVecField U φ (γ t) := by
      apply tangentSpace_ext <;> simp
    rw [heq] at hmf
    exact hmf.hasMFDerivWithinAt

/-- Graph curves $t \mapsto (t, u(t)) \in U$ are integral curves of
$A = \partial_x + \phi\partial_u$ on an open set $s \subseteq \mathbb{R}$ if and only if $u$
solves $u'(x) = \phi(x, u(x))$ on $s$. -/
theorem isODESolutionOn_iff_graph_integralCurve {U : Opens (ℝ × ℝ)} {φ : U → ℝ}
    {u : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s) (hu : ∀ x, x ∈ s → (x, u x) ∈ U)
    (p₀ : U) :
    IsODESolutionOn U φ u s ↔
      IsMIntegralCurveOn
        (fun t ↦ by classical exact if ht : t ∈ s then ⟨(t, u t), hu t ht⟩ else p₀)
        (assocVecField U φ) s := by
  classical
  set γ : ℝ → U := fun t ↦ if ht : t ∈ s then ⟨(t, u t), hu t ht⟩ else p₀
  rw [isODESolutionOn_iff_of_isOpen hs, isMIntegralCurveOn_assocVecField_iff_of_isOpen hs]
  constructor
  · rintro ⟨_, hsol⟩ t ht
    have hx_ev : (coordX U ∘ γ) =ᶠ[𝓝 t] id := by
      filter_upwards [hs.mem_nhds ht] with r hr
      simp [γ, hr]
    have hu_ev : (coordU U ∘ γ) =ᶠ[𝓝 t] u := by
      filter_upwards [hs.mem_nhds ht] with r hr
      simp [γ, hr]
    have hγt : γ t = ⟨(t, u t), hu t ht⟩ := by simp [γ, ht]
    refine ⟨(hasDerivAt_id t).congr_of_eventuallyEq hx_ev, ?_⟩
    rw [hγt]
    exact (hsol t ht).congr_of_eventuallyEq hu_ev
  · intro hγ
    refine ⟨hu, fun t ht ↦ ?_⟩
    have hu_ev : u =ᶠ[𝓝 t] (coordU U ∘ γ) := by
      filter_upwards [hs.mem_nhds ht] with r hr
      simp [γ, hr]
    have hγt : γ t = ⟨(t, u t), hu t ht⟩ := by simp [γ, ht]
    have h2 := (hγ t ht).2
    rw [hγt] at h2
    exact h2.congr_of_eventuallyEq hu_ev

/-! ### Pfaffian $1$-form $-\phi\,dx + du$, first integrals, and integrating factors -/

/-- Coordinate $1$-form $dx$ on $U \subseteq \mathbb{R}^2$. -/
def dxForm (U : Opens (ℝ × ℝ)) : TauCeti.RoughForm 𝓘(ℝ, ℝ × ℝ) U ℝ 1 :=
  TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction 𝓘(ℝ, ℝ × ℝ) (coordX U))

/-- Coordinate $1$-form $du$ on $U \subseteq \mathbb{R}^2$. -/
def duForm (U : Opens (ℝ × ℝ)) : TauCeti.RoughForm 𝓘(ℝ, ℝ × ℝ) U ℝ 1 :=
  TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction 𝓘(ℝ, ℝ × ℝ) (coordU U))

theorem dxForm_def (U : Opens (ℝ × ℝ)) :
    dxForm U = TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction 𝓘(ℝ, ℝ × ℝ) (coordX U)) := by
  rfl

theorem duForm_def (U : Opens (ℝ × ℝ)) :
    duForm U = TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction 𝓘(ℝ, ℝ × ℝ) (coordU U)) := by
  rfl

/-- Pfaffian $1$-form $-\phi\,dx + du$ on $U \subseteq \mathbb{R}^2$ associated to the ODE
$u'(x) = \phi(x, u)$ (Equation `\eqref{pfaffianeq}`). -/
def pfaffianForm (U : Opens (ℝ × ℝ)) (φ : U → ℝ) : TauCeti.RoughForm 𝓘(ℝ, ℝ × ℝ) U ℝ 1 :=
  fun p ↦ (-φ p) • dxForm U p + duForm U p

theorem pfaffianForm_def (U : Opens (ℝ × ℝ)) (φ : U → ℝ) (p : U) :
    pfaffianForm U φ p = (-φ p) • dxForm U p + duForm U p := by rfl

@[simp]
theorem dxForm_apply (U : Opens (ℝ × ℝ)) (p : U) (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    dxForm U p ![v] = (tangentCoords p v).1 := by
  rw [dxForm, TauCeti.mextDeriv_ofFunction_apply, ← mvfderiv_apply_eq_mfderiv_apply,
    mvfderiv_coordX_apply]

@[simp]
theorem duForm_apply (U : Opens (ℝ × ℝ)) (p : U) (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    duForm U p ![v] = (tangentCoords p v).2 := by
  rw [duForm, TauCeti.mextDeriv_ofFunction_apply, ← mvfderiv_apply_eq_mfderiv_apply,
    mvfderiv_coordU_apply]

@[simp]
theorem pfaffianForm_apply (U : Opens (ℝ × ℝ)) (φ : U → ℝ) (p : U)
    (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    pfaffianForm U φ p ![v] = -φ p * (tangentCoords p v).1 + (tangentCoords p v).2 := by
  simp [pfaffianForm]

theorem pfaffianForm_apply_assocVecField (U : Opens (ℝ × ℝ)) (φ : U → ℝ) (p : U) :
    pfaffianForm U φ p ![assocVecField U φ p] = 0 := by
  simp

theorem pfaffianForm_apply_partialUVec (U : Opens (ℝ × ℝ)) (φ : U → ℝ) (p : U) :
    pfaffianForm U φ p ![partialUVec U p] = 1 := by
  simp

/-- Smoothness of the scaled Pfaffian $1$-form $h(-\phi\,dx + du)$ for smooth $\phi, h \in
C^\infty(U)$. -/
theorem isSmoothForm_smul_pfaffianForm {U : Opens (ℝ × ℝ)} {φ h : U → ℝ} {n : WithTop ℕ∞}
    (hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) n φ) (hh : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) n h) :
    TauCeti.IsSmoothForm 𝓘(ℝ, ℝ × ℝ) n (fun p : U ↦ h p • pfaffianForm U φ p) := by
  have heq : (fun p : U ↦ h p • pfaffianForm U φ p) =
      fun p : U ↦ ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace 𝓘(ℝ, ℝ × ℝ) p) ℝ
        (0 : Fin 1) ((-h p * φ p) • mvfderiv 𝓘(ℝ, ℝ × ℝ) (coordX U) p +
          h p • mvfderiv 𝓘(ℝ, ℝ × ℝ) (coordU U) p) := by
    funext p
    ext v
    have hv : v = ![v 0] := by ext i; fin_cases i; rfl
    rw [hv]
    simp only [ContinuousAlternatingMap.smul_apply, pfaffianForm_apply,
      ContinuousAlternatingMap.ofSubsingleton_apply_apply, add_apply, smul_apply,
      mvfderiv_coordX_apply, mvfderiv_coordU_apply, Matrix.cons_val_zero, smul_eq_mul]
    ring
  rw [heq, TauCeti.isSmoothForm_ofSubsingleton_iff]
  have hdx : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ →L[ℝ] ℝ)) n
      (fun p : U ↦ TotalSpace.mk' (ℝ × ℝ →L[ℝ] ℝ) p (mvfderiv 𝓘(ℝ, ℝ × ℝ) (coordX U) p)) :=
    (contMDiff_coordX U (n := ω)).contMDiff_totalSpaceMk_mvfderiv.of_le le_top
  have hdu : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ →L[ℝ] ℝ)) n
      (fun p : U ↦ TotalSpace.mk' (ℝ × ℝ →L[ℝ] ℝ) p (mvfderiv 𝓘(ℝ, ℝ × ℝ) (coordU U) p)) :=
    (contMDiff_coordU U (n := ω)).contMDiff_totalSpaceMk_mvfderiv.of_le le_top
  exact ((hh.neg.mul hφ).smul_section hdx).add_section (hh.smul_section hdu)

theorem isSmoothForm_pfaffianForm {U : Opens (ℝ × ℝ)} {φ : U → ℝ} {n : WithTop ℕ∞}
    (hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) n φ) :
    TauCeti.IsSmoothForm 𝓘(ℝ, ℝ × ℝ) n (pfaffianForm U φ) := by
  simpa using isSmoothForm_smul_pfaffianForm hφ (contMDiff_const (c := (1 : ℝ)))

/-- Decomposition of the exterior derivative $dF$ in the dual coframe $(dx, -\phi\,dx + du)$:
$dF = A(F)\,dx + (\partial_u F)(-\phi\,dx + du)$. -/
theorem mextDeriv_ofFunction_eq_dx_add_pfaffian {U : Opens (ℝ × ℝ)} (φ F : U → ℝ) (p : U) :
    TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction 𝓘(ℝ, ℝ × ℝ) F) p =
      dirDerivA φ F p • dxForm U p + partialU F p • pfaffianForm U φ p := by
  ext v
  have hv : v = ![v 0] := by ext i; fin_cases i; rfl
  rw [hv, TauCeti.mextDeriv_ofFunction_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.smul_apply,
    dxForm_apply, pfaffianForm_apply, ← mvfderiv_apply_eq_mfderiv_apply, smul_eq_mul, smul_eq_mul]
  conv_lhs => rw [tangent_eq_coords_smul p (v 0)]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, dirDerivA_eq,
    partialX_def, partialU_def, dirDeriv_def, dirDeriv_def]
  ring

/-- Pointwise characterization of $dF = \mu(-\phi\,dx + du)$: it holds at $p \in U$ iff
$A(F)(p) = 0$ and $(\partial_u F)(p) = \mu(p)$. -/
theorem mextDeriv_ofFunction_eq_smul_pfaffian_iff {U : Opens (ℝ × ℝ)} {φ F μ : U → ℝ} {p : U} :
    TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction 𝓘(ℝ, ℝ × ℝ) F) p =
      μ p • pfaffianForm U φ p ↔
    dirDerivA φ F p = 0 ∧ partialU F p = μ p := by
  constructor
  · intro h
    have hA := congrArg (fun α : TangentSpace 𝓘(ℝ, ℝ × ℝ) p [⋀^Fin 1]→L[ℝ] ℝ ↦
      α ![assocVecField U φ p]) h
    have hU := congrArg (fun α : TangentSpace 𝓘(ℝ, ℝ × ℝ) p [⋀^Fin 1]→L[ℝ] ℝ ↦
      α ![partialUVec U p]) h
    simp only [TauCeti.mextDeriv_ofFunction_apply, ← mvfderiv_apply_eq_mfderiv_apply,
      ContinuousAlternatingMap.smul_apply, pfaffianForm_apply_assocVecField,
      pfaffianForm_apply_partialUVec, smul_eq_mul, mul_zero, mul_one] at hA hU
    rw [← dirDeriv_def, ← dirDerivA_def] at hA
    rw [← dirDeriv_def, ← partialU_def] at hU
    exact ⟨hA, hU⟩
  · rintro ⟨hA, hU⟩
    rw [mextDeriv_ofFunction_eq_dx_add_pfaffian φ F p, hA, hU]
    simp

/-- A smooth function $F \in C^\infty(U)$ is a first integral of the vector field
$A = \partial_x + \phi \partial_u$ if $A(F) = 0$ on $U$. -/
def IsFirstIntegral (U : Opens (ℝ × ℝ)) (φ F : U → ℝ) : Prop :=
  ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ F ∧ ∀ p : U, dirDerivA φ F p = 0

@[simp]
theorem isFirstIntegral_iff (U : Opens (ℝ × ℝ)) (φ F : U → ℝ) :
    IsFirstIntegral U φ F ↔ ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ F ∧ ∀ p : U, dirDerivA φ F p = 0 := by
  rfl

/-- Global smooth non-vanishing integrating factor $\mu \in C^\infty(U)$ for the Pfaffian
equation $-\phi\,dx + du \equiv 0$ on $U$: $\mu$ is smooth, nowhere vanishing on $U$, and there
exists $F \in C^\infty(U)$ satisfying $dF = \mu(-\phi\,dx + du)$. -/
def IsIntegratingFactor (U : Opens (ℝ × ℝ)) (φ μ : U → ℝ) : Prop :=
  ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ μ ∧ (∀ p : U, μ p ≠ 0) ∧
    ∃ F : U → ℝ, ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ F ∧
      ∀ p : U, TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction 𝓘(ℝ, ℝ × ℝ) F) p =
        μ p • pfaffianForm U φ p

theorem isIntegratingFactor_def (U : Opens (ℝ × ℝ)) (φ μ : U → ℝ) :
    IsIntegratingFactor U φ μ ↔
      ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ μ ∧ (∀ p : U, μ p ≠ 0) ∧
        ∃ F : U → ℝ, ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ F ∧
          ∀ p : U, TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction 𝓘(ℝ, ℝ × ℝ) F) p =
            μ p • pfaffianForm U φ p := by rfl

/-- Local smooth non-vanishing integrating factor $\mu \in C^\infty(U)$ on an arbitrary open set
$U \subseteq \mathbb{R}^2$ ("which can be shrunk as required"): $\mu$ is smooth, nowhere
vanishing on $U$, and around every $p \in U$ there exists an open neighborhood $W \subseteq U$
and a smooth primitive $F \in C^\infty(U)$ satisfying $dF = \mu(-\phi\,dx + du)$ on $W$. -/
def IsLocalIntegratingFactor (U : Opens (ℝ × ℝ)) (φ μ : U → ℝ) : Prop :=
  ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ μ ∧ (∀ p : U, μ p ≠ 0) ∧
    ∀ p : U, ∃ (F : U → ℝ) (W : Set U), ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ F ∧ p ∈ W ∧
      TauCeti.IsPrimitiveOn (fun q ↦ μ q • pfaffianForm U φ q) F W

theorem isLocalIntegratingFactor_def (U : Opens (ℝ × ℝ)) (φ μ : U → ℝ) :
    IsLocalIntegratingFactor U φ μ ↔
      ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ μ ∧ (∀ p : U, μ p ≠ 0) ∧
        ∀ p : U, ∃ (F : U → ℝ) (W : Set U), ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ F ∧ p ∈ W ∧
          TauCeti.IsPrimitiveOn (fun q ↦ μ q • pfaffianForm U φ q) F W := by rfl

theorem IsIntegratingFactor.isLocalIntegratingFactor {U : Opens (ℝ × ℝ)} {φ μ : U → ℝ}
    (h : IsIntegratingFactor U φ μ) : IsLocalIntegratingFactor U φ μ := by
  rcases h with ⟨hμ, hne, F, hF, hdF⟩
  refine ⟨hμ, hne, fun p ↦ ⟨F, univ, hF, mem_univ p, ?_⟩⟩
  exact TauCeti.isPrimitiveOn_univ_of_mextDeriv_eq (hF.mdifferentiable (by simp)) (funext hdF)

/-- Chain rule for $t \mapsto F(\gamma(t))$ along any curve $\gamma : \mathbb{R} \to U$ locally
matching the graph $(t, u(t))$:
$\frac{d}{dx} (F \circ \gamma)(x) = \partial_x F(x, u(x)) + u'(x)\,\partial_u F(x, u(x))$. -/
theorem hasDerivAt_comp_graph {U : Opens (ℝ × ℝ)} {F : U → ℝ}
    (hF : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ F) {u : ℝ → ℝ} {γ : ℝ → U} {x u' : ℝ}
    (hx : (x, u x) ∈ U) (hu : HasDerivAt u u' x)
    (hγ : Subtype.val ∘ γ =ᶠ[𝓝 x] fun t ↦ (t, u t)) :
    HasDerivAt (F ∘ γ)
      (partialX F ⟨(x, u x), hx⟩ + u' * partialU F ⟨(x, u x), hx⟩) x := by
  let p₀ : U := ⟨(x, u x), hx⟩
  have hγx : γ x = p₀ := Subtype.ext hγ.self_of_nhds
  have hx_ev : (coordX U ∘ γ) =ᶠ[𝓝 x] id :=
    hγ.mono fun t ht ↦ by simpa [Function.comp_apply] using congrArg Prod.fst ht
  have hu_ev : (coordU U ∘ γ) =ᶠ[𝓝 x] u :=
    hγ.mono fun t ht ↦ by simpa [Function.comp_apply] using congrArg Prod.snd ht
  have hmf := hasMFDerivAt_curve_of_coords
    ((hasDerivAt_id x).congr_of_eventuallyEq hx_ev)
    (hu.congr_of_eventuallyEq hu_ev)
  have hd := TauCeti.Manifold.hasDerivAt_comp_curve
    (hF.contMDiffAt.mdifferentiableAt (by simp)) hmf
  refine hd.congr_deriv ?_
  rw [← dirDeriv_def (vecFieldOfCoords (fun _ ↦ 1) (fun _ ↦ u')) F (γ x), dirDeriv_eq_coords, hγx]
  simp only [tangentCoords_vecFieldOfCoords, one_mul]
  rfl

/-- Any first integral $F$ ($A(F) = 0$) is constant along every solution $u$ of the ODE
$u'(x) = \phi(x, u(x))$ on a preconnected open set $s \subseteq \mathbb{R}$. -/
theorem isFirstIntegral_const_along_solution {U : Opens (ℝ × ℝ)} {φ F : U → ℝ}
    (hF : IsFirstIntegral U φ F) {u : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hconn : IsPreconnected s) (hu : ∀ x, x ∈ s → (x, u x) ∈ U)
    (hsol : ∀ x (hx : x ∈ s), HasDerivAt u (φ ⟨(x, u x), hu x hx⟩) x)
    {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) :
    F ⟨(x, u x), hu x hx⟩ = F ⟨(y, u y), hu y hy⟩ := by
  classical
  let p₀ : U := ⟨(x, u x), hu x hx⟩
  let γ : ℝ → U := fun t ↦ if ht : t ∈ s then ⟨(t, u t), hu t ht⟩ else p₀
  have hdg : ∀ t (ht : t ∈ s), HasDerivAt (F ∘ γ) 0 t := by
    intro t ht
    have hγev : Subtype.val ∘ γ =ᶠ[𝓝 t] fun r ↦ (r, u r) := by
      filter_upwards [hs.mem_nhds ht] with r hr
      simp [γ, hr]
    have hd := hasDerivAt_comp_graph hF.1 (hu t ht) (hsol t ht) hγev
    have hA := hF.2 ⟨(t, u t), hu t ht⟩
    rw [dirDerivA_eq] at hA
    rwa [hA] at hd
  have hzero : s.EqOn (deriv (F ∘ γ)) 0 := fun t ht ↦ (hdg t ht).deriv
  have hdiff : DifferentiableOn ℝ (F ∘ γ) s := fun t ht ↦
    (hdg t ht).differentiableAt.differentiableWithinAt
  have heq := IsOpen.is_const_of_deriv_eq_zero hs hconn hdiff hzero hx hy
  simpa [γ, hx, hy] using heq

/-- Equivalence between ODE solutions $u'(x) = \phi(x, u(x))$ on a nonempty preconnected open set
$s \subseteq \mathbb{R}$ and level sets $F(x, u(x)) = C$ of a smooth primitive satisfying
$dF = \mu(-\phi\,dx + du)$ with nowhere-vanishing integrating factor $\mu$. -/
theorem isODESolutionOn_iff_exists_const_of_mextDeriv_eq {U : Opens (ℝ × ℝ)} {φ F μ : U → ℝ}
    (hF : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ F) (hμ : ∀ p : U, μ p ≠ 0)
    (hdF : ∀ p : U, TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction 𝓘(ℝ, ℝ × ℝ) F) p =
      μ p • pfaffianForm U φ p)
    {u : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s) (hconn : IsPreconnected s) (hne : s.Nonempty)
    (huU : ∀ x, x ∈ s → (x, u x) ∈ U) (hudiff : DifferentiableOn ℝ u s) :
    IsODESolutionOn U φ u s ↔ ∃ C : ℝ, ∀ x (hx : x ∈ s), F ⟨(x, u x), huU x hx⟩ = C := by
  classical
  have hAF : IsFirstIntegral U φ F :=
    ⟨hF, fun p ↦ (mextDeriv_ofFunction_eq_smul_pfaffian_iff.mp (hdF p)).1⟩
  rw [isODESolutionOn_iff_of_isOpen hs]
  constructor
  · rintro ⟨_, hsol⟩
    obtain ⟨x₀, hx₀⟩ := hne
    exact ⟨F ⟨(x₀, u x₀), huU x₀ hx₀⟩, fun x hx ↦
      isFirstIntegral_const_along_solution hAF hs hconn huU hsol hx hx₀⟩
  · rintro ⟨C, hC⟩
    refine ⟨huU, fun x hx ↦ ?_⟩
    set p : U := ⟨(x, u x), huU x hx⟩
    let γ : ℝ → U := fun t ↦ if ht : t ∈ s then ⟨(t, u t), huU t ht⟩ else p
    have hγev : Subtype.val ∘ γ =ᶠ[𝓝 x] fun t ↦ (t, u t) := by
      filter_upwards [hs.mem_nhds hx] with t ht
      simp [γ, ht]
    have hudx : HasDerivAt u (deriv u x) x :=
      (hudiff x hx).differentiableAt (hs.mem_nhds hx) |>.hasDerivAt
    have hcomp := hasDerivAt_comp_graph hF (huU x hx) hudx hγev
    have hconst : (F ∘ γ) =ᶠ[𝓝 x] fun _ ↦ C := by
      filter_upwards [hs.mem_nhds hx] with t ht
      simp [γ, ht, hC t ht]
    have hzero : partialX F p + deriv u x * partialU F p = 0 :=
      hcomp.unique ((hasDerivAt_const x C).congr_of_eventuallyEq hconst)
    obtain ⟨hAp, hUp⟩ := mextDeriv_ofFunction_eq_smul_pfaffian_iff.mp (hdF p)
    rw [dirDerivA_eq] at hAp
    have hmul : μ p * (deriv u x - φ p) = 0 := by
      rw [← hUp]
      linarith
    have hdu : deriv u x = φ p := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (hμ p))
    rwa [← hdu]

end
end Papers.arxiv_2404_14352
