module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katarzyna Grabowska, Paweł Korzeb, Kuba
   Krawczyk, "Tulczyjew triple on the Atiyah algebroid with connection", arXiv:2401.01700 (v1),
   https://arxiv.org/abs/2401.01700. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_01700.TulczyjewClassical
public import Papers.arxiv_2401_01700.AdjointBundle
public import TauCeti.Geometry.Manifold.LieAlgebroid.Tangent
import Mathlib.Analysis.Calculus.Deriv.Mul
import TauCeti.Geometry.Lie.InvariantVectorField.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CurveInTotalSpace

/-!
# Classical Dynamics, Tangent Lie Algebroid Morphism, and Lie Group Tulczyjew Triple

Formalizes Sections 2.1–2.3 (`main.tex` lines 157–250) of Grabowska–Korzeb–Krawczyk, *Tulczyjew
triple on the Atiyah algebroid with connection* (`arXiv:2401.01700v1`), under standard Lean axioms:

* Classical Lagrangian and Hamiltonian dynamics (`lagrangianDifferential`, `lagrangianDynamics`,
  `legendreMap`, `hamiltonianDifferential`, `hamiltonianDynamics`) and local phase equations.
* Double vector bundle morphism `tangentAlgebroidEpsilon` (`ε = α_M⁻¹`) encoding the canonical
  tangent Lie algebroid `TauCeti.LieAlgebroid.tangent I M`.
* Left-trivialized Tulczyjew triple on a Lie group `G` (`lieGroupAlpha`, `lieGroupBeta`,
  `lieGroupGamma`), compatibility with `tulczyjewAlpha` and `tulczyjewBeta` via left-invariant
  trivializations, and reduction to the Lie algebra `𝔤` (`lieAlgebraEpsilon`, `lieAlgebraEta`).
-/

public section

noncomputable section

open Bundle Filter Set TauCeti
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2401_01700

private lemma cotangent_ext {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ F HB}
    {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
    {a b : CotangentBundle IB B} (h1 : a.1 = b.1)
    (h2 : ∀ v : F, a.2 ((tangentSpaceCastModel IB a.1).symm v) =
      b.2 ((tangentSpaceCastModel IB b.1).symm v)) : a = b := by
  rcases a with ⟨xa, fa⟩; rcases b with ⟨xb, fb⟩; cases h1
  exact TotalSpace.ext rfl (heq_of_eq <| ContinuousLinearMap.ext fun w ↦ by
    simpa using h2 (tangentSpaceCastModel IB xa w))

private lemma tangent_ext {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ F HB}
    {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
    {a b : TangentBundle IB B} (h1 : a.1 = b.1)
    (h2 : tangentSpaceCastModel IB a.1 a.2 = tangentSpaceCastModel IB b.1 b.2) : a = b := by
  rcases a with ⟨xa, va⟩; rcases b with ⟨xb, vb⟩; cases h1
  exact TotalSpace.ext rfl (heq_of_eq <| (tangentSpaceCastModel IB xa).injective h2)

private def extChartCurve {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {HB : Type*} [TopologicalSpace HB] (IB : ModelWithCorners ℝ F HB)
    {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
    (x : B) (v : TangentSpace IB x) (t : ℝ) : B :=
  (extChartAt IB x).symm (extChartAt IB x x + t • tangentSpaceCastModel IB x v)

private lemma hasMFDerivAt_extChartAt_curve {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {HB : Type*} [TopologicalSpace HB] (IB : ModelWithCorners ℝ F HB)
    {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB 1 B] [IB.Boundaryless]
    (x : B) (v : TangentSpace IB x) :
    extChartCurve IB x v 0 = x ∧
    HasMFDerivAt 𝓘(ℝ, ℝ) IB (extChartCurve IB x v) 0 ((1 : ℝ →L[ℝ] ℝ).smulRight v) := by
  refine ⟨by simp [extChartCurve], ?_⟩
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, F)
      (fun t : ℝ ↦ extChartAt IB x x + t • tangentSpaceCastModel IB x v) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (tangentSpaceCastModel IB x v)) :=
    (((hasDerivAt_id (0 : ℝ)).smul_const (tangentSpaceCastModel IB x v)
      |>.const_add (extChartAt IB x x)).congr_deriv (one_smul ℝ _)).hasFDerivAt.hasMFDerivAt
  have h2 : HasMFDerivAt 𝓘(ℝ, F) IB (extChartAt IB x).symm (extChartAt IB x x)
      (tangentSpaceCastModel IB x).symm.toContinuousLinearMap := by
    have hm := mdifferentiableWithinAt_extChartAt_symm (I := IB) (mem_extChartAt_target x)
    rw [ModelWithCorners.range_eq_univ IB, mdifferentiableWithinAt_univ] at hm
    have hinv := TangentBundle.symmL_trivializationAt (I := IB) (mem_chart_source HB x)
    rw [ModelWithCorners.range_eq_univ IB, mfderivWithin_univ] at hinv
    have hEq : mfderiv 𝓘(ℝ, F) IB (extChartAt IB x).symm (extChartAt IB x x) =
        (tangentSpaceCastModel IB x).symm.toContinuousLinearMap := by
      rw [← hinv]; ext u; exact TauCeti.Manifold.symmL_trivializationAt_self x u
    exact hEq ▸ hm.hasMFDerivAt
  have h2' : HasMFDerivAt 𝓘(ℝ, F) IB (extChartAt IB x).symm
      (extChartAt IB x x + (0 : ℝ) • tangentSpaceCastModel IB x v)
      (tangentSpaceCastModel IB x).symm.toContinuousLinearMap := by rwa [zero_smul, add_zero]
  have hEq : (tangentSpaceCastModel IB x).symm.toContinuousLinearMap ∘SL
      ((1 : ℝ →L[ℝ] ℝ).smulRight (tangentSpaceCastModel IB x v)) =
      (1 : ℝ →L[ℝ] ℝ).smulRight v := by ext; simp
  exact hEq ▸ (h2'.comp (0 : ℝ) h1)

private lemma hasDerivAt_section_comp_curve
    {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : M → Type*} [∀ x, TopologicalSpace (V x)] [TopologicalSpace (Bundle.TotalSpace F V)]
    [FiberBundle F V] {s : M → Bundle.TotalSpace F V} {q : ℝ → M} {x : M} {v : TangentSpace I x}
    (hq0 : q 0 = x) (hqd : HasMFDerivAt 𝓘(ℝ, ℝ) I q 0 ((1 : ℝ →L[ℝ] ℝ).smulRight v))
    (hs : MDifferentiableAt I (I.prod 𝓘(ℝ, F)) s x) :
    HasDerivAt (fun r ↦ extChartAt I (s (q 0)).proj (s (q r)).proj)
        ((mfderiv I (I.prod 𝓘(ℝ, F)) s x v).1) 0 ∧
      HasDerivAt (fun r ↦ (trivializationAt F V (s (q 0)).proj (s (q r))).2)
        ((mfderiv I (I.prod 𝓘(ℝ, F)) s x v).2) 0 := by
  subst hq0
  have hEq : mfderiv I (I.prod 𝓘(ℝ, F)) s (q 0) ∘SL ((1 : ℝ →L[ℝ] ℝ).smulRight v) =
      (1 : ℝ →L[ℝ] ℝ).smulRight (mfderiv I (I.prod 𝓘(ℝ, F)) s (q 0) v) := by ext; simp
  exact ((TauCeti.Manifold.hasMFDerivAt_totalSpace_curve_iff (IB := I) (F := F) (V := V)
    (z := s ∘ q)).1 (hEq ▸ (hs.hasMFDerivAt.comp (0 : ℝ) hqd))).2

section ClassicalManifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-! ### Section 3: Classical Lagrangian & Hamiltonian dynamics and Lie algebroid DVB morphism -/

section DynamicsAndAlgebroid

variable [IsManifold I ∞ M]
variable (φ : TangentBundle (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (CotangentBundle I M))
variable (ψ : CotangentBundle I.tangent (TangentBundle I M))
variable (θ : CotangentBundle (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (CotangentBundle I M))

/-- Exterior differential `dL : TM → T^*(TM)` of a Lagrangian `L : TM → ℝ`. -/
@[expose] def lagrangianDifferential (L : TangentBundle I M → ℝ) (v : TangentBundle I M) :
    CotangentBundle I.tangent (TangentBundle I M) := ⟨v, mvfderiv I.tangent L v⟩
@[simp] theorem lagrangianDifferential_proj (L : TangentBundle I M → ℝ) (v : TangentBundle I M) :
    (lagrangianDifferential I L v).1 = v := by rfl
@[simp] theorem lagrangianDifferential_snd_apply (L : TangentBundle I M → ℝ)
    (v : TangentBundle I M) (w : TangentSpace I.tangent (lagrangianDifferential I L v).1) :
    (lagrangianDifferential I L v).2 w = mvfderiv I.tangent L v w := by rfl
theorem piTM_lagrangianDifferential (L : TangentBundle I M → ℝ) (v : TangentBundle I M) :
    piTM I (lagrangianDifferential I L v) = v := by rfl

/-- Classical Lagrangian dynamics `𝒟 = α_M⁻¹(dL(TM)) ⊆ T(T^*M)`. -/
@[expose] def lagrangianDynamics (L : TangentBundle I M → ℝ) :
    Set (TangentBundle (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (CotangentBundle I M)) :=
  tulczyjewAlpha I ⁻¹' Set.range (lagrangianDifferential I L)
theorem lagrangianDynamics_eq_image (L : TangentBundle I M → ℝ) :
    lagrangianDynamics I L = tulczyjewAlphaInv I '' Set.range (lagrangianDifferential I L) := by
  ext x; constructor
  · rintro ⟨v, hv⟩
    exact ⟨lagrangianDifferential I L v, ⟨v, rfl⟩, by rw [hv, tulczyjewAlpha_left_inv]⟩
  · rintro ⟨_, ⟨v, rfl⟩, rfl⟩; exact ⟨v, (tulczyjewAlpha_right_inv I _).symm⟩

/-- Legendre map `λ_L = ξ_{T^*M} ∘ dL : TM → T^*M`. -/
@[expose]
def legendreMap (L : TangentBundle I M → ℝ) (v : TangentBundle I M) : CotangentBundle I M :=
  xiTStarM I (lagrangianDifferential I L v)
@[simp] theorem legendreMap_proj (L : TangentBundle I M → ℝ) (v : TangentBundle I M) :
    (legendreMap I L v).1 = v.1 := by rfl
@[simp] theorem legendreMap_snd_apply (L : TangentBundle I M → ℝ) (v : TangentBundle I M)
    (u : TangentSpace I (legendreMap I L v).1) :
    (legendreMap I L v).2 u = mvfderiv I.tangent L v (verticalLiftVec I v.2 u) :=
  xiTStarM_snd_apply I (lagrangianDifferential I L v) u

/-- Commutativity of the Lagrangian side of the Tulczyjew triple: any `φ ∈ 𝒟` projects to `T^*M`
via `λ_L ∘ Tπ_M`. -/
theorem tauTStarM_mem_lagrangianDynamics (L : TangentBundle I M → ℝ)
    (hφ : φ ∈ lagrangianDynamics I L) :
    tauTStarM I φ = legendreMap I L (tangentPiM I φ) := by
  rcases hφ with ⟨v, hv⟩
  have hv' : v = tangentPiM I φ := by have := congrArg (piTM I) hv; simpa using this
  subst hv'; rw [← xiTStarM_tulczyjewAlpha I φ, ← hv]; rfl

/-- Local Euler–Lagrange characterization of `𝒟 = α_M⁻¹(dL(TM))`: `p = ∂L/∂q̇` and `ṗ = ∂L/∂q`. -/
theorem mem_lagrangianDynamics_iff (L : TangentBundle I M → ℝ) :
    φ ∈ lagrangianDynamics I L ↔
      (∀ dv : E,
        φ.1.2 ((tangentSpaceCastModel I φ.1.1).symm dv) =
          mvfderiv I.tangent L (tangentPiM I φ)
            ((tangentSpaceCastModel I.tangent (tangentPiM I φ)).symm ((0 : E), dv))) ∧
      (∀ dq : E,
        (tangentSpaceCastModel (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) φ.1 φ.2).2 dq =
          mvfderiv I.tangent L (tangentPiM I φ)
            ((tangentSpaceCastModel I.tangent (tangentPiM I φ)).symm (dq, (0 : E)))) := by
  constructor
  · rintro ⟨v, hv⟩
    have hv' : v = tangentPiM I φ := by have := congrArg (piTM I) hv; simpa using this
    subst hv'
    have hev : ∀ u : E × E,
        mvfderiv I.tangent L (tangentPiM I φ)
            ((tangentSpaceCastModel I.tangent (tangentPiM I φ)).symm u) =
          (tangentSpaceCastModel (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) φ.1 φ.2).2 u.1 +
            φ.1.2 ((tangentSpaceCastModel I φ.1.1).symm u.2) := fun u ↦ by
      have h := congrArg (fun x : CotangentBundle I.tangent (TangentBundle I M) ↦
        x.2 ((tangentSpaceCastModel I.tangent x.1).symm u)) hv
      rwa [tulczyjewAlpha_snd_apply, ContinuousLinearEquiv.apply_symm_apply,
        lagrangianDifferential_snd_apply, lagrangianDifferential_proj] at h
    exact ⟨fun dv ↦ by simpa using (hev (0, dv)).symm, fun dq ↦ by simpa using (hev (dq, 0)).symm⟩
  · rintro ⟨hp, hpdot⟩
    refine ⟨tangentPiM I φ, cotangent_ext rfl fun v ↦ ?_⟩
    rw [lagrangianDifferential_snd_apply, lagrangianDifferential_proj, tulczyjewAlpha_snd_apply,
      ContinuousLinearEquiv.apply_symm_apply, hp v.2, hpdot v.1, ← map_add]
    congr 1; rw [← map_add]; congr 1; exact Prod.ext (by simp) (by simp)

/-- Exterior differential `dH : T^*M → T^*(T^*M)` of a Hamiltonian `H : T^*M → ℝ`. -/
@[expose] def hamiltonianDifferential (H : CotangentBundle I M → ℝ) (z : CotangentBundle I M) :
    CotangentBundle (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (CotangentBundle I M) :=
  ⟨z, mvfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) H z⟩
@[simp] theorem hamiltonianDifferential_proj (H : CotangentBundle I M → ℝ)
    (z : CotangentBundle I M) : (hamiltonianDifferential I H z).1 = z := by rfl
@[simp] theorem hamiltonianDifferential_snd_apply (H : CotangentBundle I M → ℝ)
    (z : CotangentBundle I M)
    (w : TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (hamiltonianDifferential I H z).1) :
    (hamiltonianDifferential I H z).2 w = mvfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) H z w := by rfl
theorem piTStarM_hamiltonianDifferential (H : CotangentBundle I M → ℝ)
    (z : CotangentBundle I M) : piTStarM I (hamiltonianDifferential I H z) = z := by rfl

/-- Classical Hamiltonian dynamics `𝒟_H = β_M⁻¹(dH(T^*M)) ⊆ T(T^*M)`. -/
@[expose] def hamiltonianDynamics (H : CotangentBundle I M → ℝ) :
    Set (TangentBundle (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (CotangentBundle I M)) :=
  tulczyjewBeta I ⁻¹' Set.range (hamiltonianDifferential I H)
theorem hamiltonianDynamics_eq_image [FiniteDimensional ℝ E] (H : CotangentBundle I M → ℝ) :
    hamiltonianDynamics I H = tulczyjewBetaInv I '' Set.range (hamiltonianDifferential I H) := by
  ext x; constructor
  · rintro ⟨z, hz⟩
    exact ⟨hamiltonianDifferential I H z, ⟨z, rfl⟩, by rw [hz, tulczyjewBeta_left_inv]⟩
  · rintro ⟨_, ⟨z, rfl⟩, rfl⟩; exact ⟨z, (tulczyjewBeta_right_inv I _).symm⟩

/-- Commutativity of the Hamiltonian side of the Tulczyjew triple. -/
theorem xiTM_mem_hamiltonianDynamics [FiniteDimensional ℝ E] (H : CotangentBundle I M → ℝ)
    (hφ : φ ∈ hamiltonianDynamics I H) :
    xiTM I (hamiltonianDifferential I H (tauTStarM I φ)) = tangentPiM I φ := by
  rcases hφ with ⟨z, hz⟩
  have hz' : z = φ.1 := by have := congrArg (piTStarM I) hz; simpa using this
  subst hz'; rw [tauTStarM_apply, hz, xiTM_tulczyjewBeta]

/-- Local Hamilton equations characterization of `𝒟_H = β_M⁻¹(dH(T^*M))`: `q̇ = ∂H/∂p` and
`ṗ = -∂H/∂q`. -/
theorem mem_hamiltonianDynamics_iff (H : CotangentBundle I M → ℝ) :
    φ ∈ hamiltonianDynamics I H ↔
      (∀ dp : E →L[ℝ] ℝ,
        dp (tangentSpaceCastModel (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) φ.1 φ.2).1 =
          mvfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) H φ.1
            ((tangentSpaceCastModel (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) φ.1).symm ((0 : E), dp))) ∧
      (∀ dq : E,
        (tangentSpaceCastModel (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) φ.1 φ.2).2 dq =
          -mvfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) H φ.1
            ((tangentSpaceCastModel (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) φ.1).symm
              (dq, (0 : E →L[ℝ] ℝ)))) := by
  constructor
  · rintro ⟨z, hz⟩
    have hz' : z = φ.1 := by have := congrArg (piTStarM I) hz; simpa using this
    subst hz'
    have hev : ∀ u : E × (E →L[ℝ] ℝ),
        mvfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) H φ.1
            ((tangentSpaceCastModel (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) φ.1).symm u) =
          u.2 (tangentSpaceCastModel (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) φ.1 φ.2).1 -
            (tangentSpaceCastModel (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) φ.1 φ.2).2 u.1 := fun u ↦ by
      have h := congrArg (fun x : CotangentBundle (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (CotangentBundle I M) ↦
        x.2 ((tangentSpaceCastModel (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) x.1).symm u)) hz
      rwa [tulczyjewBeta_snd_apply_eq, ContinuousLinearEquiv.apply_symm_apply,
        hamiltonianDifferential_snd_apply, hamiltonianDifferential_proj] at h
    exact ⟨fun dp ↦ by simpa using (hev (0, dp)).symm,
      fun dq ↦ by have h := hev (dq, 0); simp only [zero_apply, zero_sub] at h; linarith⟩
  · rintro ⟨hqdot, hpdot⟩
    refine ⟨φ.1, cotangent_ext rfl fun v ↦ ?_⟩
    rw [hamiltonianDifferential_snd_apply, hamiltonianDifferential_proj, tulczyjewBeta_snd_apply_eq,
      ContinuousLinearEquiv.apply_symm_apply, hqdot v.2, hpdot v.1, sub_neg_eq_add, add_comm,
      ← map_add]
    congr 1; rw [← map_add]; congr 1; exact Prod.ext (by simp) (by simp)

/-- Double vector bundle morphism `ε = α_M⁻¹ : T^*(TM) → T(T^*M)` encoding the canonical tangent
Lie algebroid `TauCeti.LieAlgebroid.tangent I M`. -/
@[expose] def tangentAlgebroidEpsilon :
    TangentBundle (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (CotangentBundle I M) := tulczyjewAlphaInv I ψ
@[simp] theorem tangentAlgebroidEpsilon_eq :
    tangentAlgebroidEpsilon I ψ = tulczyjewAlphaInv I ψ := by rfl

/-- Commutativity of the Lie algebroid double vector bundle diagram for `E = TM` with anchor
`ρ_{TM} = id` and Poisson map `ε ∘ γ_{TM} = β_M⁻¹`. -/
theorem tangentAlgebroidEpsilon_dvb_comm [FiniteDimensional ℝ E] :
    tangentPiM I (tangentAlgebroidEpsilon I ψ) =
      ⟨(piTM I ψ).1, (TauCeti.LieAlgebroid.tangent I M).anchor (piTM I ψ).1 (piTM I ψ).2⟩ ∧
    tauTStarM I (tangentAlgebroidEpsilon I ψ) = xiTStarM I ψ ∧
    (tauTStarM I (tangentAlgebroidEpsilon I ψ)).1 = (piTM I ψ).1 ∧
    tangentAlgebroidEpsilon I (dufourGamma I θ) = tulczyjewBetaInv I θ := by
  refine ⟨?_, rfl, rfl, by
    rw [tangentAlgebroidEpsilon_eq, dufourGamma_def, tulczyjewAlpha_left_inv]⟩
  rw [tangentAlgebroidEpsilon_eq, tangentPiM_tulczyjewAlphaInv]
  exact TotalSpace.ext rfl (heq_of_eq (TauCeti.LieAlgebroid.tangent_anchor_apply _ _).symm)

end DynamicsAndAlgebroid

end ClassicalManifold

/-! ### Section 4: Tulczyjew triple on a Lie group `G` and its reduction to `𝔤` -/

section LieGroupTriple

variable
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] (IG : ModelWithCorners ℝ EG HG)
  (G : Type*) [TopologicalSpace G] [ChartedSpace HG G] [Group G]
  (g : G) (A B C : StrongDual ℝ (GroupLieAlgebra IG G)) (X Y Z : GroupLieAlgebra IG G)

/-- Trivialized Dufour isomorphism `γ̃_{TG}(g, A, C, X) = (g, X, -C, A)`. -/
@[expose] def lieGroupGamma (t : G × StrongDual ℝ (GroupLieAlgebra IG G) ×
    StrongDual ℝ (GroupLieAlgebra IG G) × GroupLieAlgebra IG G) :
    G × GroupLieAlgebra IG G × StrongDual ℝ (GroupLieAlgebra IG G) ×
      StrongDual ℝ (GroupLieAlgebra IG G) := (t.1, t.2.2.2, -t.2.2.1, t.2.1)
/-- Inverse trivialized Dufour isomorphism `γ̃_{TG}⁻¹(g, X, C, A) = (g, A, -C, X)`. -/
@[expose] def lieGroupGammaInv (t : G × GroupLieAlgebra IG G × StrongDual ℝ (GroupLieAlgebra IG G) ×
    StrongDual ℝ (GroupLieAlgebra IG G)) :
    G × StrongDual ℝ (GroupLieAlgebra IG G) × StrongDual ℝ (GroupLieAlgebra IG G) ×
      GroupLieAlgebra IG G := (t.1, t.2.2.2, -t.2.2.1, t.2.1)
@[simp] theorem lieGroupGamma_apply : lieGroupGamma IG G (g, A, C, X) = (g, X, -C, A) := by rfl
@[simp] theorem lieGroupGammaInv_apply :
    lieGroupGammaInv IG G (g, X, C, A) = (g, A, -C, X) := by rfl
@[simp] theorem lieGroupGamma_left_inv (t) : lieGroupGammaInv IG G (lieGroupGamma IG G t) = t := by
  rcases t with ⟨g, A, C, X⟩; simp
@[simp] theorem lieGroupGamma_right_inv (t) : lieGroupGamma IG G (lieGroupGammaInv IG G t) = t := by
  rcases t with ⟨g, X, C, A⟩; simp

/-- Left trivialization `G × 𝔤 → TG`, `(g, X) ↦ ⟨g, T l_g(X)⟩`. -/
@[expose] def lieLeftTrivTG (p : G × GroupLieAlgebra IG G) : TangentBundle IG G :=
  ⟨p.1, mulInvariantVectorField (I := IG) (G := G) p.2 p.1⟩
@[simp] theorem lieLeftTrivTG_proj (p : G × GroupLieAlgebra IG G) :
    (lieLeftTrivTG IG G p).1 = p.1 := by rfl
@[simp] theorem lieLeftTrivTG_snd (p : G × GroupLieAlgebra IG G) :
    (lieLeftTrivTG IG G p).2 = mulInvariantVectorField (I := IG) (G := G) p.2 p.1 := by rfl

/-- Left trivialization `G × 𝔤^* → T^*G`, `(g, A) ↦ ⟨g, A ∘ T l_{g⁻¹}⟩`. -/
@[expose]
def lieLeftTrivTStarG (p : G × StrongDual ℝ (GroupLieAlgebra IG G)) : CotangentBundle IG G :=
  ⟨p.1, p.2.comp (mfderiv IG IG (p.1⁻¹ * ·) p.1)⟩
@[simp] theorem lieLeftTrivTStarG_proj (p : G × StrongDual ℝ (GroupLieAlgebra IG G)) :
    (lieLeftTrivTStarG IG G p).1 = p.1 := by rfl
@[simp] theorem lieLeftTrivTStarG_snd_apply (p : G × StrongDual ℝ (GroupLieAlgebra IG G))
    (v : TangentSpace IG (lieLeftTrivTStarG IG G p).1) :
    (lieLeftTrivTStarG IG G p).2 v = p.2 (mfderiv IG IG (p.1⁻¹ * ·) p.1 v) := by rfl

section SmoothLieGroup

variable [LieGroup IG ∞ G]

/-- Left trivialization `G × 𝔤 × 𝔤 × 𝔤 → T(TG)` sending `(g, X, Y, Z)` to `T(X^L)(Y^L g) + Z^V`. -/
@[expose] def lieLeftTrivTTG : TangentBundle IG.tangent (TangentBundle IG G) :=
  let base := tangentMap IG IG.tangent
    (fun h : G ↦ (⟨h, mulInvariantVectorField (I := IG) (G := G) X h⟩ : TangentBundle IG G))
    ⟨g, mulInvariantVectorField (I := IG) (G := G) Y g⟩
  coreAdd IG base ((tangentSpaceCastModel IG base.1.1).symm
    (tangentSpaceCastModel IG g (mulInvariantVectorField (I := IG) (G := G) Z g)))

theorem tauTM_lieLeftTrivTTG :
    tauTM IG (lieLeftTrivTTG IG G g X Y Z) = lieLeftTrivTG IG G (g, X) := by
  dsimp only [lieLeftTrivTTG]; rw [tauTM_coreAdd, tauTM_apply]; rfl

@[simp] theorem tangentTauM_lieLeftTrivTTG :
    tangentTauM IG (lieLeftTrivTTG IG G g X Y Z) = lieLeftTrivTG IG G (g, Y) := by
  have hX : MDifferentiableAt IG IG.tangent
      (fun h : G ↦ (⟨h, mulInvariantVectorField (I := IG) (G := G) X h⟩ : TangentBundle IG G)) g :=
    (contMDiff_mulInvariantVectorField_infty (I := IG) (G := G) X g).mdifferentiableAt (by simp)
  dsimp only [lieLeftTrivTTG]
  rw [tangentTauM_coreAdd, tangentMap_vectorField_apply _ hX, tangentTauM_apply]
  exact TotalSpace.ext rfl (heq_of_eq <| by simp [lieLeftTrivTG])

/-- Left trivialization `G × 𝔤^* × 𝔤 × 𝔤^* → T(T^*G)` sending `(g, A, X, B)` to
`T(A^L)(X^L g) ˙+ B^L_g`. -/
@[expose]
def lieLeftTrivTTStarG : TangentBundle (IG.prod 𝓘(ℝ, EG →L[ℝ] ℝ)) (CotangentBundle IG G) :=
  tangentCotangentCoreAdd IG
    (tangentMap IG (IG.prod 𝓘(ℝ, EG →L[ℝ] ℝ)) (fun h : G ↦ lieLeftTrivTStarG IG G (h, A))
      ⟨g, mulInvariantVectorField (I := IG) (G := G) X g⟩)
    (B.comp (mfderiv IG IG (g⁻¹ * ·) g))

private lemma contMDiff_lieLeftTrivTStarG_section :
    ContMDiff IG (IG.prod 𝓘(ℝ, EG →L[ℝ] ℝ)) ∞ (fun h : G ↦ lieLeftTrivTStarG IG G (h, A)) := by
  intro g
  have hf : ContMDiffAt (IG.prod IG) IG ∞ (Function.uncurry fun h y : G ↦ h⁻¹ * y) (g, g) :=
    (contMDiff_mul (I := IG) (n := ∞) (G := G)).contMDiffAt.comp (g, g)
      (((contMDiff_inv (I := IG) (n := ∞) (G := G)).comp contMDiff_fst).prodMk
        contMDiff_snd).contMDiffAt
  exact TauCeti.CotangentBundle.contMDiffAt_mk_comp_mfderiv_uncurry (IX := IG) (I := IG) (J := IG)
    (m := ∞) (n := ∞) (Ψ := fun _ : G ↦ (⟨(1 : G), A⟩ : CotangentBundle IG G)) (g := id)
    (f := fun h y : G ↦ h⁻¹ * y) (z₀ := g) (fun h ↦ (inv_mul_cancel h).symm)
    contMDiffAt_const contMDiffAt_id hf (by simp)

theorem tauTStarM_lieLeftTrivTTStarG :
    tauTStarM IG (lieLeftTrivTTStarG IG G g A B X) = lieLeftTrivTStarG IG G (g, A) := by rfl

@[simp] theorem tangentPiM_lieLeftTrivTTStarG :
    tangentPiM IG (lieLeftTrivTTStarG IG G g A B X) = lieLeftTrivTG IG G (g, X) := by
  dsimp only [lieLeftTrivTTStarG]; rw [tangentPiM_tangentCotangentCoreAdd]
  have hs := ((contMDiff_lieLeftTrivTStarG_section IG G A) g).mdifferentiableAt (by simp)
  have hcomp := tangentMap_comp_at (I := IG) (I' := IG.prod 𝓘(ℝ, EG →L[ℝ] ℝ)) (I'' := IG)
    (g := Bundle.TotalSpace.proj) (f := fun h : G ↦ lieLeftTrivTStarG IG G (h, A))
    ⟨g, mulInvariantVectorField (I := IG) (G := G) X g⟩
    (Bundle.mdifferentiableAt_proj (IB := IG) (fun x : G ↦ TangentSpace IG x →L[ℝ] ℝ)) hs
  change tangentMap (IG.prod 𝓘(ℝ, EG →L[ℝ] ℝ)) IG Bundle.TotalSpace.proj _ = _
  rw [← hcomp]; exact congrFun tangentMap_id _

/-- Tangent pairing in the left trivialization of `G`:
`⟨⟨(g, A, X, B), (g, Y, X, Z)⟩⟩ = B(Y) + A(Z)`. -/
theorem tangentCotangentPairing_lieLeftTriv [IG.Boundaryless] :
    tangentCotangentPairing IG (lieLeftTrivTTStarG IG G g A B X)
      (lieLeftTrivTTG IG G g Y X Z) = B Y + A Z := by
  let v : TangentSpace IG g := mulInvariantVectorField (I := IG) (G := G) X g
  let q := extChartCurve IG g v
  obtain ⟨hq0, hq_d⟩ := hasMFDerivAt_extChartAt_curve IG g v
  change q 0 = g at hq0; change HasMFDerivAt 𝓘(ℝ, ℝ) IG q 0 ((1 : ℝ →L[ℝ] ℝ).smulRight v) at hq_d
  let γφ : ℝ → CotangentBundle IG G := fun t ↦ lieLeftTrivTStarG IG G (q t, A + t • B)
  let γw : ℝ → TangentBundle IG G := fun t ↦ lieLeftTrivTG IG G (q t, Y + t • Z)
  have hγφ0 : γφ 0 = (lieLeftTrivTTStarG IG G g A B X).1 := by
    rw [← tauTStarM_apply, tauTStarM_lieLeftTrivTTStarG]
    dsimp only [γφ]; rw [hq0, zero_smul, add_zero]
  have hγw0 : γw 0 = (lieLeftTrivTTG IG G g Y X Z).1 := by
    rw [← tauTM_apply, tauTM_lieLeftTrivTTG]; dsimp only [γw]; rw [hq0, zero_smul, add_zero]
  have hC := fun (α : StrongDual ℝ (GroupLieAlgebra IG G)) ↦
    hasDerivAt_section_comp_curve IG (F := EG →L[ℝ] ℝ) (V := fun x : G ↦ TangentSpace IG x →L[ℝ] ℝ)
      (s := fun h : G ↦ lieLeftTrivTStarG IG G (h, α)) hq0 hq_d
      (((contMDiff_lieLeftTrivTStarG_section IG G α) g).mdifferentiableAt (by simp))
  have hT := fun (W : GroupLieAlgebra IG G) ↦
    hasDerivAt_section_comp_curve IG (F := EG) (V := TangentSpace IG)
      (s := fun h : G ↦ (⟨h, mulInvariantVectorField (I := IG) (G := G) W h⟩ : TangentBundle IG G))
      hq0 hq_d ((contMDiff_mulInvariantVectorField_infty (I := IG) (G := G) W g).mdifferentiableAt
        (by simp))
  have hq_base : ∀ᶠ t in 𝓝 (0 : ℝ), q t ∈ (trivializationAt EG (TangentSpace IG) g).baseSet :=
    hq_d.continuousAt.preimage_mem_nhds (by
      rw [hq0]; exact (trivializationAt EG (TangentSpace IG) g).open_baseSet.mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt _ _ _))
  let eC := trivializationAt (EG →L[ℝ] ℝ) (fun x : G ↦ TangentSpace IG x →L[ℝ] ℝ)
  let eT := trivializationAt EG (TangentSpace IG : G → Type _)
  have hdφ : HasMFDerivAt 𝓘(ℝ, ℝ) (IG.prod 𝓘(ℝ, EG →L[ℝ] ℝ)) γφ 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (lieLeftTrivTTStarG IG G g A B X).2) := by
    have htriv : (fun t ↦ (eC (γφ 0).1 (γφ t)).2) =ᶠ[𝓝 0] fun t ↦
        (eC (lieLeftTrivTStarG IG G (q 0, A)).1 (lieLeftTrivTStarG IG G (q t, A))).2 +
          t • (eC (lieLeftTrivTStarG IG G (q 0, B)).1 (lieLeftTrivTStarG IG G (q t, B))).2 :=
      Filter.Eventually.of_forall fun t ↦ by
        change (eC (q 0) (γφ t)).2 =
          (eC (q 0) (lieLeftTrivTStarG IG G (q t, A))).2 +
            t • (eC (q 0) (lieLeftTrivTStarG IG G (q t, B))).2
        rw [hq0]; dsimp only [eC]
        simp only [← TauCeti.Manifold.extChartAt_totalSpace_apply_snd (IB := IG) (F := EG →L[ℝ] ℝ)
          (V := fun x : G ↦ TangentSpace IG x →L[ℝ] ℝ) (TotalSpace.mk' (EG →L[ℝ] ℝ) g 0),
          TauCeti.CotangentBundle.extChartAt_apply]
        ext u; change (A + t • B) _ = A _ + t * B _; simp; rfl
    have hderiv_triv : HasDerivAt (fun t ↦ (eC (γφ 0).1 (γφ t)).2)
        (lieLeftTrivTTStarG IG G g A B X).2.2 0 := by
      refine (((hC A).2.add ((hasDerivAt_id (0 : ℝ)).smul (hC B).2)).congr_of_eventuallyEq
        htriv).congr_deriv ?_
      have hB0 : (eC g (lieLeftTrivTStarG IG G (g, B))).2 =
          (B.comp (mfderiv IG IG (g⁻¹ * ·) g)).comp
            (tangentSpaceCastModel IG g).symm.toContinuousLinearMap := by
        ext u; dsimp only [eC]
        rw [← TauCeti.Manifold.extChartAt_totalSpace_apply_snd (IB := IG) (F := EG →L[ℝ] ℝ)
          (V := fun x : G ↦ TangentSpace IG x →L[ℝ] ℝ) (TotalSpace.mk' (EG →L[ℝ] ℝ) g 0),
          TauCeti.CotangentBundle.extChartAt_apply]
        change B (mfderiv IG IG (g⁻¹ * ·) g ((eT g).symmL ℝ g u)) = _
        rw [TauCeti.Manifold.symmL_trivializationAt_self]; rfl
      ext u
      change ((mfderiv IG (IG.prod 𝓘(ℝ, EG →L[ℝ] ℝ))
          (fun h : G ↦ lieLeftTrivTStarG IG G (h, A)) g v).2 u) +
          ((0 : ℝ) * ((mfderiv IG (IG.prod 𝓘(ℝ, EG →L[ℝ] ℝ))
            (fun h : G ↦ lieLeftTrivTStarG IG G (h, B)) g v).2 u) +
          (1 : ℝ) * (eC (q 0) (lieLeftTrivTStarG IG G (q 0, B))).2 u) = _
      rw [zero_mul, zero_add, one_mul, hq0, hB0]; rfl
    exact (TauCeti.Manifold.hasMFDerivAt_totalSpace_curve_iff (IB := IG) (F := EG →L[ℝ] ℝ)
      (V := fun x : G ↦ TangentSpace IG x →L[ℝ] ℝ)
      (a := (lieLeftTrivTTStarG IG G g A B X).2.1)
      (b := (lieLeftTrivTTStarG IG G g A B X).2.2)).2
      ⟨(FiberBundle.continuousAt_totalSpace (EG →L[ℝ] ℝ) γφ).2
        ⟨hq_d.continuousAt, hderiv_triv.continuousAt⟩, (hC A).1, hderiv_triv⟩
  have hdw : HasMFDerivAt 𝓘(ℝ, ℝ) IG.tangent γw 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (lieLeftTrivTTG IG G g Y X Z).2) := by
    have htriv : (fun t ↦ (eT (γw 0).1 (γw t)).2) =ᶠ[𝓝 0] fun t ↦
        (eT (q 0) (⟨q t, mulInvariantVectorField Y (q t)⟩ : TangentBundle IG G)).2 +
          t • (eT (q 0) (⟨q t, mulInvariantVectorField Z (q t)⟩ : TangentBundle IG G)).2 :=
      hq_base.mono fun t ht ↦ by
        dsimp only [γw, lieLeftTrivTG, eT]; rw [hq0]
        simp only [← (trivializationAt EG (TangentSpace IG) g).continuousLinearMapAt_apply_of_mem
          (R := ℝ) ht]
        rw [mulInvariantVectorField_add, mulInvariantVectorField_smul, Pi.add_apply, Pi.smul_apply,
          map_add, map_smul]
    have hderiv_triv : HasDerivAt (fun t ↦ (eT (γw 0).1 (γw t)).2)
        (lieLeftTrivTTG IG G g Y X Z).2.2 0 := by
      refine (((hT Y).2.add ((hasDerivAt_id (0 : ℝ)).smul (hT Z).2)).congr_of_eventuallyEq
        htriv).congr_deriv ?_
      change (mfderiv IG IG.tangent _ g v).2 + ((0 : ℝ) • (mfderiv IG IG.tangent _ g v).2 +
        (1 : ℝ) • (eT (q 0) ⟨q 0, mulInvariantVectorField Z (q 0)⟩).2) = _
      rw [zero_smul, zero_add, one_smul, hq0]; dsimp only [eT]
      rw [← (trivializationAt EG (TangentSpace IG) g).continuousLinearMapAt_apply_of_mem
          (R := ℝ) (FiberBundle.mem_baseSet_trivializationAt _ _ _),
        TauCeti.Manifold.continuousLinearMapAt_trivializationAt_self]
      dsimp only [lieLeftTrivTTG]; rw [coreAdd_snd]; rfl
    have hbase_d : HasDerivAt (fun r ↦ extChartAt IG (γw 0).1 (γw r).1)
        (lieLeftTrivTTG IG G g Y X Z).2.1 0 := by
      rw [show (lieLeftTrivTTG IG G g Y X Z).2.1 = (mfderiv IG IG.tangent (fun h : G ↦
        (⟨h, mulInvariantVectorField (I := IG) (G := G) Y h⟩ : TangentBundle IG G)) g v).1 by
        dsimp only [lieLeftTrivTTG]; rw [coreAdd_snd]; rfl]; exact (hT Y).1
    exact (TauCeti.Manifold.hasMFDerivAt_totalSpace_curve_iff (IB := IG) (F := EG)
      (V := TangentSpace IG) (a := (lieLeftTrivTTG IG G g Y X Z).2.1)
      (b := (lieLeftTrivTTG IG G g Y X Z).2.2)).2
      ⟨(FiberBundle.continuousAt_totalSpace EG γw).2 ⟨hq_d.continuousAt, hderiv_triv.continuousAt⟩,
        hbase_d, hderiv_triv⟩
  have h1 := hasDerivAt_tangentCotangentPairing IG (lieLeftTrivTTStarG IG G g A B X)
    (lieLeftTrivTTG IG G g Y X Z) γφ γw (fun _ ↦ rfl) hγφ0 hγw0 hdφ hdw
  have hval : (fun t ↦ (γφ t).2 ((rfl : (γφ t).1 = (γw t).1).symm ▸ (γw t).2)) =
      fun t : ℝ ↦ A Y + t * (B Y + A Z) + t * t * B Z := by
    funext t; change (A + t • B) (mfderiv IG IG ((q t)⁻¹ * ·) (q t)
      (mulInvariantVectorField (Y + t • Z) (q t))) = _
    rw [TauCeti.mfderiv_inv_mul_mulInvariantVectorField]
    simp only [add_apply, smul_apply, map_add, map_smul, smul_eq_mul]; ring
  rw [hval] at h1
  exact h1.unique (((((hasDerivAt_id (0 : ℝ)).mul_const (B Y + A Z)).const_add (A Y)).add
    (((hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_id (0 : ℝ))).mul_const (B Z))).congr_deriv (by simp))

end SmoothLieGroup

section FiniteDimLieGroup

variable [FiniteDimensional ℝ EG] [LieGroup IG ∞ G]

/-- Trivialized Tulczyjew isomorphism `α̃_G(g, A, X, B) = (g, X, B - ad^*_X A, A)`. -/
@[expose] def lieGroupAlpha (t : G × StrongDual ℝ (GroupLieAlgebra IG G) × GroupLieAlgebra IG G ×
    StrongDual ℝ (GroupLieAlgebra IG G)) :
    G × GroupLieAlgebra IG G × StrongDual ℝ (GroupLieAlgebra IG G) ×
      StrongDual ℝ (GroupLieAlgebra IG G) :=
  (t.1, t.2.2.1, t.2.2.2 - adDual (IG := IG) t.2.2.1 t.2.1, t.2.1)
/-- Inverse trivialized Tulczyjew isomorphism `α̃_G⁻¹(g, X, C, A) = (g, A, X, C + ad^*_X A)`. -/
@[expose] def lieGroupAlphaInv (t : G × GroupLieAlgebra IG G × StrongDual ℝ (GroupLieAlgebra IG G) ×
    StrongDual ℝ (GroupLieAlgebra IG G)) :
    G × StrongDual ℝ (GroupLieAlgebra IG G) × GroupLieAlgebra IG G ×
      StrongDual ℝ (GroupLieAlgebra IG G) :=
  (t.1, t.2.2.2, t.2.1, t.2.2.1 + adDual (IG := IG) t.2.1 t.2.2.2)
@[simp] theorem lieGroupAlpha_apply :
    lieGroupAlpha IG G (g, A, X, B) = (g, X, B - adDual (IG := IG) X A, A) := by rfl
@[simp] theorem lieGroupAlphaInv_apply :
    lieGroupAlphaInv IG G (g, X, C, A) = (g, A, X, C + adDual (IG := IG) X A) := by rfl
@[simp] theorem lieGroupAlpha_left_inv (t) : lieGroupAlphaInv IG G (lieGroupAlpha IG G t) = t := by
  rcases t with ⟨g, A, X, B⟩; simp
@[simp] theorem lieGroupAlpha_right_inv (t) : lieGroupAlpha IG G (lieGroupAlphaInv IG G t) = t := by
  rcases t with ⟨g, X, C, A⟩; simp

/-- Trivialized Tulczyjew isomorphism `α̃_G` packaged as an equivalence. -/
@[expose] def lieGroupAlphaEquiv :
    (G × StrongDual ℝ (GroupLieAlgebra IG G) × GroupLieAlgebra IG G ×
      StrongDual ℝ (GroupLieAlgebra IG G)) ≃
    (G × GroupLieAlgebra IG G × StrongDual ℝ (GroupLieAlgebra IG G) ×
      StrongDual ℝ (GroupLieAlgebra IG G)) where
  toFun := lieGroupAlpha IG G; invFun := lieGroupAlphaInv IG G
  left_inv := lieGroupAlpha_left_inv IG G; right_inv := lieGroupAlpha_right_inv IG G

/-- Trivialized symplectic isomorphism `β̃_G(g, A, X, B) = (g, A, -B + ad^*_X A, X)`. -/
@[expose] def lieGroupBeta (t : G × StrongDual ℝ (GroupLieAlgebra IG G) × GroupLieAlgebra IG G ×
    StrongDual ℝ (GroupLieAlgebra IG G)) :
    G × StrongDual ℝ (GroupLieAlgebra IG G) × StrongDual ℝ (GroupLieAlgebra IG G) ×
      GroupLieAlgebra IG G :=
  (t.1, t.2.1, -t.2.2.2 + adDual (IG := IG) t.2.2.1 t.2.1, t.2.2.1)
/-- Inverse trivialized symplectic isomorphism `β̃_G⁻¹(g, A, C, X) = (g, A, X, -C + ad^*_X A)`. -/
@[expose] def lieGroupBetaInv (t : G × StrongDual ℝ (GroupLieAlgebra IG G) ×
    StrongDual ℝ (GroupLieAlgebra IG G) × GroupLieAlgebra IG G) :
    G × StrongDual ℝ (GroupLieAlgebra IG G) × GroupLieAlgebra IG G ×
      StrongDual ℝ (GroupLieAlgebra IG G) :=
  (t.1, t.2.1, t.2.2.2, -t.2.2.1 + adDual (IG := IG) t.2.2.2 t.2.1)
@[simp] theorem lieGroupBeta_apply :
    lieGroupBeta IG G (g, A, X, B) = (g, A, -B + adDual (IG := IG) X A, X) := by rfl
@[simp] theorem lieGroupBetaInv_apply :
    lieGroupBetaInv IG G (g, A, C, X) = (g, A, X, -C + adDual (IG := IG) X A) := by rfl
@[simp] theorem lieGroupBeta_left_inv (t) : lieGroupBetaInv IG G (lieGroupBeta IG G t) = t := by
  rcases t with ⟨g, A, X, B⟩; simp [lieGroupBeta, lieGroupBetaInv, add_assoc]
@[simp] theorem lieGroupBeta_right_inv (t) : lieGroupBeta IG G (lieGroupBetaInv IG G t) = t := by
  rcases t with ⟨g, A, C, X⟩; simp [lieGroupBeta, lieGroupBetaInv, add_assoc]

/-- Trivialized symplectic isomorphism `β̃_G` packaged as an equivalence. -/
@[expose] def lieGroupBetaEquiv :
    (G × StrongDual ℝ (GroupLieAlgebra IG G) × GroupLieAlgebra IG G ×
      StrongDual ℝ (GroupLieAlgebra IG G)) ≃
    (G × StrongDual ℝ (GroupLieAlgebra IG G) × StrongDual ℝ (GroupLieAlgebra IG G) ×
      GroupLieAlgebra IG G) where
  toFun := lieGroupBeta IG G; invFun := lieGroupBetaInv IG G
  left_inv := lieGroupBeta_left_inv IG G; right_inv := lieGroupBeta_right_inv IG G

/-- Commutativity of the trivialized Lie group Tulczyjew triple and `β̃_G = γ̃_{TG}⁻¹ ∘ α̃_G`. -/
theorem lieGroupTriple_comm :
    ((lieGroupBeta IG G (g, A, X, B)).1, (lieGroupBeta IG G (g, A, X, B)).2.1) = (g, A) ∧
    ((lieGroupAlpha IG G (g, A, X, B)).1, (lieGroupAlpha IG G (g, A, X, B)).2.1) = (g, X) ∧
    lieGroupBeta IG G (g, A, X, B) = lieGroupGammaInv IG G (lieGroupAlpha IG G (g, A, X, B)) :=
  ⟨rfl, rfl, by simp [lieGroupBeta, lieGroupGammaInv, lieGroupAlpha, sub_eq_add_neg, add_comm]⟩

/-- Canonical flip in the left trivialization of `T(TG)`:
`κ_G(g, X, Y, Z) = (g, Y, X, Z - ⁅X, Y⁆)`. -/
theorem canonicalFlip_lieLeftTrivTTG :
    let : CompleteSpace EG := FiniteDimensional.completeSpace ℝ EG
    let : LieGroup IG (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)
    canonicalFlip IG (lieLeftTrivTTG IG G g X Y Z) = lieLeftTrivTTG IG G g Y X (Z - ⁅X, Y⁆) := by
  intro _ _
  have hM := fun W : GroupLieAlgebra IG G ↦
    (contMDiff_mulInvariantVectorField_infty (I := IG) (G := G) W g).mdifferentiableAt (by simp)
  dsimp only [lieLeftTrivTTG]
  rw [canonicalFlip_coreAdd, canonicalFlip_tangentMap_vectorField_eq_coreAdd _ _ (hM Y) (hM X)]
  erw [coreAdd_add]; congr 1
  change VectorField.mlieBracket IG (mulInvariantVectorField Y) (mulInvariantVectorField X) g +
    mulInvariantVectorField Z g = mulInvariantVectorField (Z - ⁅X, Y⁆) g
  rw [(congrFun (mulInvariantVector_mlieBracket (I := IG) (G := G) Y X) g).symm,
    ← GroupLieAlgebra.bracket_def, ← Pi.add_apply, ← mulInvariantVectorField_add,
    ← lie_skew X Y, sub_eq_add_neg, add_comm, neg_neg]

/-- Evaluation of `tulczyjewAlpha` on the left-trivialized `T(T^*G)` recovers
`lieGroupAlpha (g, A, X, B) = (g, X, B - ad^*_X A, A)`. -/
theorem tulczyjewAlpha_lieLeftTriv [IG.Boundaryless] :
    (tulczyjewAlpha IG (lieLeftTrivTTStarG IG G g A B X)).2 (lieLeftTrivTTG IG G g X Y Z).2 =
      (lieGroupAlpha IG G (g, A, X, B)).2.2.1 Y + (lieGroupAlpha IG G (g, A, X, B)).2.2.2 Z := by
  let : CompleteSpace EG := FiniteDimensional.completeSpace ℝ EG
  let : LieGroup IG (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)
  have hproj : (tulczyjewAlpha IG (lieLeftTrivTTStarG IG G g A B X)).1 =
      (lieLeftTrivTTG IG G g X Y Z).1 := by
    rw [tulczyjewAlpha_proj, tangentPiM_lieLeftTrivTTStarG, ← tauTM_apply, tauTM_lieLeftTrivTTG]
  refine (tulczyjewAlpha_pairing IG (lieLeftTrivTTStarG IG G g A B X)
    (lieLeftTrivTTG IG G g X Y Z).2).trans ?_
  rw [show (⟨(tulczyjewAlpha IG (lieLeftTrivTTStarG IG G g A B X)).1,
      (lieLeftTrivTTG IG G g X Y Z).2⟩ : TangentBundle IG.tangent (TangentBundle IG G)) =
      lieLeftTrivTTG IG G g X Y Z from tangent_ext hproj rfl,
    canonicalFlip_lieLeftTrivTTG, tangentCotangentPairing_lieLeftTriv, lieGroupAlpha_apply]
  simp [adDual_apply]; ring

/-- Evaluation of `tulczyjewBeta` on the left-trivialized `T(T^*G)` recovers
`lieGroupBeta (g, A, X, B) = (g, A, -B + ad^*_X A, X)`. -/
theorem tulczyjewBeta_lieLeftTriv [IG.Boundaryless] :
    (tulczyjewBeta IG (lieLeftTrivTTStarG IG G g A B X)).2
        (lieLeftTrivTTStarG IG G g A C Y).2 =
      (lieGroupBeta IG G (g, A, X, B)).2.2.1 Y + C (lieGroupBeta IG G (g, A, X, B)).2.2.2 := by
  let φ := lieLeftTrivTTStarG IG G g A B X
  let ψ := tulczyjewAlpha IG φ; let θ := tulczyjewBeta IG φ
  have hγ : ψ = dufourGamma IG θ := by rw [dufourGamma_def, tulczyjewBeta_left_inv]
  have hf : (⟨θ.1, (lieLeftTrivTTStarG IG G g A C Y).2⟩ :
      TangentBundle (IG.prod 𝓘(ℝ, EG →L[ℝ] ℝ)) (CotangentBundle IG G)) =
      lieLeftTrivTTStarG IG G g A C Y := tangent_ext rfl rfl
  have hu : (⟨ψ.1, (lieLeftTrivTTG IG G g X Y 0).2⟩ :
      TangentBundle IG.tangent (TangentBundle IG G)) = lieLeftTrivTTG IG G g X Y 0 :=
    tangent_ext (by
      change (tulczyjewAlpha IG (lieLeftTrivTTStarG IG G g A B X)).1 = _
      rw [tulczyjewAlpha_proj, tangentPiM_lieLeftTrivTTStarG, ← tauTM_apply, tauTM_lieLeftTrivTTG])
      rfl
  have h1 := ((eq_dufourGamma_iff IG ψ θ).1 hγ).2 (lieLeftTrivTTStarG IG G g A C Y).2
    (lieLeftTrivTTG IG G g X Y 0).2
    (by rw [hf, hu, tangentPiM_lieLeftTrivTTStarG, tangentTauM_lieLeftTrivTTG])
  rw [hf, hu, tangentCotangentPairing_lieLeftTriv, map_zero, add_zero,
    show ψ.2 (lieLeftTrivTTG IG G g X Y 0).2 = (B - adDual (IG := IG) X A) Y by
      simpa [ψ, φ] using tulczyjewAlpha_lieLeftTriv IG G g A B X Y 0] at h1
  change θ.2 _ = (-B + adDual (IG := IG) X A) Y + C X
  change θ.2 _ + (B Y - adDual (IG := IG) X A Y) = C X at h1
  change θ.2 _ = (-B Y + adDual (IG := IG) X A Y) + C X; linarith

/-! #### Reduction of the Lie group Tulczyjew triple to the Lie algebra `𝔤` -/

/-- Reduced Tulczyjew map `ε = α̃_𝔤⁻¹ : 𝔤 × 𝔤^* → 𝔤^* × 𝔤^*`, `(X, A) ↦ (A, ad^*_X A)`, encoding
the Lie algebroid structure of `𝔤` over a point. -/
@[expose] def lieAlgebraEpsilon (p : GroupLieAlgebra IG G × StrongDual ℝ (GroupLieAlgebra IG G)) :
    StrongDual ℝ (GroupLieAlgebra IG G) × StrongDual ℝ (GroupLieAlgebra IG G) :=
  (p.2, adDual (IG := IG) p.1 p.2)
/-- Reduced inverse symplectic map `η = β̃_𝔤⁻¹ : 𝔤^* × 𝔤 → 𝔤^* × 𝔤^*`, `(A, X) ↦ (A, ad^*_X A)`. -/
@[expose] def lieAlgebraEta (p : StrongDual ℝ (GroupLieAlgebra IG G) × GroupLieAlgebra IG G) :
    StrongDual ℝ (GroupLieAlgebra IG G) × StrongDual ℝ (GroupLieAlgebra IG G) :=
  (p.1, adDual (IG := IG) p.2 p.1)
/-- Reduced Tulczyjew relation `α̃_𝔤` from `𝔤^* × 𝔤^*` to `𝔤 × 𝔤^*`. -/
@[expose] def lieAlgebraAlphaRel
    (p : StrongDual ℝ (GroupLieAlgebra IG G) × StrongDual ℝ (GroupLieAlgebra IG G))
    (q : GroupLieAlgebra IG G × StrongDual ℝ (GroupLieAlgebra IG G)) : Prop :=
  lieAlgebraEpsilon IG G q = p
/-- Reduced symplectic relation `β̃_𝔤` from `𝔤^* × 𝔤^*` to `𝔤^* × 𝔤`. -/
@[expose] def lieAlgebraBetaRel
    (p : StrongDual ℝ (GroupLieAlgebra IG G) × StrongDual ℝ (GroupLieAlgebra IG G))
    (q : StrongDual ℝ (GroupLieAlgebra IG G) × GroupLieAlgebra IG G) : Prop :=
  lieAlgebraEta IG G q = p
@[simp] theorem lieAlgebraEpsilon_apply :
    lieAlgebraEpsilon IG G (X, A) = (A, adDual (IG := IG) X A) := by rfl
@[simp] theorem lieAlgebraEta_apply :
    lieAlgebraEta IG G (A, X) = (A, adDual (IG := IG) X A) := by rfl
theorem lieAlgebraAlphaRel_iff :
    lieAlgebraAlphaRel IG G (A, B) (X, C) ↔ C = A ∧ adDual (IG := IG) X C = B := by
  simp [lieAlgebraAlphaRel, Prod.ext_iff]
theorem lieAlgebraBetaRel_iff :
    lieAlgebraBetaRel IG G (A, B) (C, X) ↔ C = A ∧ adDual (IG := IG) X C = B := by
  simp [lieAlgebraBetaRel, Prod.ext_iff]

/-- Left-action reduction of `α̃_G⁻¹` on the reducible coisotropic locus `{(g, X, 0, A)}` to
`ε = α̃_𝔤⁻¹ : 𝔤 × 𝔤^* → 𝔤^* × 𝔤^*`. -/
theorem lieGroupAlphaInv_reduces_to_lieAlgebraEpsilon :
    let t := lieGroupAlphaInv IG G (g, X, 0, A)
    (t.2.1, t.2.2.2) = lieAlgebraEpsilon IG G (X, A) := by
  simp [lieGroupAlphaInv, lieAlgebraEpsilon]

/-- Left-action reduction of `β̃_G⁻¹` on the reducible coisotropic locus `{(g, A, 0, X)}` to
`η = β̃_𝔤⁻¹ : 𝔤^* × 𝔤 → 𝔤^* × 𝔤^*`. -/
theorem lieGroupBetaInv_reduces_to_lieAlgebraEta :
    let t := lieGroupBetaInv IG G (g, A, 0, X)
    (t.2.1, t.2.2.2) = lieAlgebraEta IG G (A, X) := by
  simp [lieGroupBetaInv, lieAlgebraEta]

/-- Double vector bundle morphism properties of `ε = α̃_𝔤⁻¹`: it covers `id` on `𝔤^*`, is linear
in both vector bundle structures, and satisfies `η(A, X) = ε(X, A)`. -/
theorem lieAlgebraEpsilon_dvb (X₁ X₂ : GroupLieAlgebra IG G)
    (A₁ A₂ : StrongDual ℝ (GroupLieAlgebra IG G)) (c : ℝ) :
    (lieAlgebraEpsilon IG G (X, A)).1 = A ∧
    (lieAlgebraEpsilon IG G (X, A₁ + A₂)).2 =
      (lieAlgebraEpsilon IG G (X, A₁)).2 + (lieAlgebraEpsilon IG G (X, A₂)).2 ∧
    (lieAlgebraEpsilon IG G (X, c • A)).2 = c • (lieAlgebraEpsilon IG G (X, A)).2 ∧
    (lieAlgebraEpsilon IG G (X₁ + X₂, A)).2 =
      (lieAlgebraEpsilon IG G (X₁, A)).2 + (lieAlgebraEpsilon IG G (X₂, A)).2 ∧
    (lieAlgebraEpsilon IG G (c • X, A)).2 = c • (lieAlgebraEpsilon IG G (X, A)).2 ∧
    lieAlgebraEta IG G (A, X) = lieAlgebraEpsilon IG G (X, A) := by
  let : CompleteSpace EG := FiniteDimensional.completeSpace ℝ EG
  let : LieGroup IG (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)
  exact ⟨rfl, by ext; simp [adDual_apply], by ext; simp [adDual_apply],
    by ext; simp [adDual_apply, add_lie], by ext; simp [adDual_apply, smul_lie], rfl⟩

end FiniteDimLieGroup

end LieGroupTriple

end Papers.arxiv_2401_01700

end
