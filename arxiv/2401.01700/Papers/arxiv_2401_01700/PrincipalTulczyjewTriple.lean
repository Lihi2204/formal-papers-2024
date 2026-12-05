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

public import Papers.arxiv_2401_01700.PrincipalTulczyjew

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.Tangent
import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable
import Mathlib.Geometry.Manifold.VectorBundle.Pullback
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CurveInTotalSpace
import TauCeti.Geometry.Manifold.VectorBundle.Translate
import TauCeti.Topology.VectorBundle.Pullback

/-!
# Trivialized Dufour Map, Symplectic Isomorphism, and Principal Bundle Dynamics

Formalizes Sections 4.10–4.12 (`main.tex` lines 605–686) of Grabowska–Korzeb–Krawczyk, *Tulczyjew
triple on the Atiyah algebroid with connection* (`arXiv:2401.01700v1`), under standard Lean axioms:

* Trivialized Dufour canonical isomorphism `trivGammaTP` (`γ̃_{TP}`,
  `\eqref{eq:triv_canonical_iso}`),
  its Lagrangian generating-function characterization `\eqref{eq:generating_of_submanifold}`, and
  conjugacy to `dufourGamma (IB.prod IG)`.
* Trivialized symplectic isomorphism `trivBetaP` (`β̃_P`, `\eqref{eq:triv_beta}`), relation
  `β̃_P = γ̃_{TP}⁻¹ ∘ α̃_P`, conjugacy to `tulczyjewBeta (IB.prod IG)`, and diagram commutativity
  `\eqref{xy:triple_on_P}`.
* Trivialized Lagrangian dynamics `\eqref{eq:dynamics}` and repaired Hamiltonian dynamics
  `\eqref{eq:dynamics_ham}` (`main.tex` L669–685).
-/

public section

noncomputable section

open Bundle Filter Manifold MulOpposite Set TauCeti VectorField
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2401_01700

section BaseVars

variable
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [ContMDiffFiberBundle ∞ G P IB IG]

/-! ### Section 4.9: Intrinsic pairing and conjugacy of `α_P` and `α̃_P` -/

private lemma hasMFDerivAt_of_tangentMap_one
    {EM HM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM)
    [TopologicalSpace M] [ChartedSpace HM M]
    {γ : ℝ → M} (hmd : MDifferentiableAt 𝓘(ℝ, ℝ) IM γ 0)
    {z : M} (h0 : γ 0 = z) {v : TangentSpace IM z}
    (hvel : tangentMap 𝓘(ℝ, ℝ) IM γ
      ⟨(0 : ℝ), (NormedSpace.fromTangentSpace (0 : ℝ)).symm 1⟩ = ⟨z, v⟩) :
    HasMFDerivAt 𝓘(ℝ, ℝ) IM γ 0 ((1 : ℝ →L[ℝ] ℝ).smulRight v) := by
  subst h0
  have hv' : (tangentMap 𝓘(ℝ, ℝ) IM γ
      ⟨(0 : ℝ), (NormedSpace.fromTangentSpace (0 : ℝ)).symm 1⟩).2 = v :=
    eq_of_heq (TotalSpace.ext_iff.mp hvel).2
  have hsmul : mfderiv 𝓘(ℝ, ℝ) IM γ 0 = (1 : ℝ →L[ℝ] ℝ).smulRight v := by
    refine ContinuousLinearMap.ext fun r ↦ ?_
    let e1 : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ) :=
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℝ)).symm (1 : ℝ)
    let c : ℝ := NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℝ) r
    have hr : r = c • e1 := by
      apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℝ)).injective
      rw [map_smul, ContinuousLinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
    have h1 : mfderiv 𝓘(ℝ, ℝ) IM γ 0 r = c • (mfderiv 𝓘(ℝ, ℝ) IM γ 0 e1) :=
      (congrArg (mfderiv 𝓘(ℝ, ℝ) IM γ 0) hr).trans (map_smul (mfderiv 𝓘(ℝ, ℝ) IM γ 0) c e1)
    have h2 : (((1 : ℝ →L[ℝ] ℝ).smulRight v :
        TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ) →L[ℝ] TangentSpace IM (γ 0)) r) = c • v := by
      change ((1 : ℝ →L[ℝ] ℝ) c) • v = c • v
      rw [one_apply_eq_self]
    exact h1.trans ((congrArg (c • ·) hv').trans h2.symm)
  exact hsmul ▸ hmd.hasMFDerivAt

private lemma PrincipalConnection.hasMFDerivAt_curve_trivTStarP_symm
    (conn : PrincipalConnection IB IG G P) (p : ManifoldTotalSpace G P)
    (uB : TangentSpace IB (principalProj G P p)) (Y : GroupLieAlgebra IG G)
    (φ0 : TangentSpace IB (principalProj G P p) →L[ℝ] ℝ)
    (φv : TangentSpace (IB.prod 𝓘(ℝ, EB →L[ℝ] ℝ))
      (⟨principalProj G P p, φ0⟩ : CotangentBundle IB B))
    (A Bdot : StrongDual ℝ (GroupLieAlgebra IG G))
    {γ_p : ℝ → ManifoldTotalSpace G P} (hγp0 : γ_p 0 = p)
    (hγp_d : HasMFDerivAt 𝓘(ℝ, ℝ) (IB.prod IG) γ_p 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (conn.trivTP.symm ⟨p, uB, Y⟩).2))
    (γ_φ_fib : ∀ t : ℝ, TangentSpace IB (principalProj G P (γ_p t)) →L[ℝ] ℝ)
    (hγφ0 : (⟨principalProj G P (γ_p 0), γ_φ_fib 0⟩ : CotangentBundle IB B) =
      ⟨principalProj G P p, φ0⟩)
    (hγφ_d : HasMFDerivAt 𝓘(ℝ, ℝ) (IB.prod 𝓘(ℝ, EB →L[ℝ] ℝ))
      (fun t ↦ (⟨principalProj G P (γ_p t), γ_φ_fib t⟩ : CotangentBundle IB B)) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight φv)) :
    let γ_Φ : ℝ → CotangentBundle (IB.prod IG) (ManifoldTotalSpace G P) :=
      fun t ↦ conn.trivTStarP.symm ⟨γ_p t, γ_φ_fib t, A + t • Bdot⟩
    let Φ_tot := conn.trivTTStarP.symm
      ⟨p, ⟨(⟨principalProj G P p, φ0⟩ : CotangentBundle IB B), φv⟩, rfl, A, Y, Bdot⟩
    γ_Φ 0 = Φ_tot.1 ∧
    HasMFDerivAt 𝓘(ℝ, ℝ) ((IB.prod IG).prod 𝓘(ℝ, (EB × EG) →L[ℝ] ℝ)) γ_Φ 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight Φ_tot.2) := by
  intro γ_Φ Φ_tot
  let γ_φ : ℝ → CotangentBundle IB B := fun t ↦ ⟨principalProj G P (γ_p t), γ_φ_fib t⟩
  have hγΦ0 : γ_Φ 0 = Φ_tot.1 := by
    dsimp only [γ_Φ, Φ_tot]
    have h0 : A + (0 : ℝ) • Bdot = A := by rw [zero_smul, add_zero]
    rw [h0]
    have htriv_eq : (⟨γ_p 0, (γ_φ 0).2, A⟩ : TrivCotangent IB IG G P) = ⟨p, φ0, A⟩ := by
      have hgen : ∀ (q₁ q₂ : ManifoldTotalSpace G P) (hq : q₁ = q₂)
          (z₁ z₂ : CotangentBundle IB B) (hz : z₁ = z₂)
          (e₁ : z₁.1 = principalProj G P q₁) (e₂ : z₂.1 = principalProj G P q₂),
          (⟨q₁, e₁ ▸ z₁.2, A⟩ : TrivCotangent IB IG G P) = ⟨q₂, e₂ ▸ z₂.2, A⟩ := by
        rintro q₁ _ rfl ⟨_, _⟩ _ rfl e₁ e₂; cases Subsingleton.elim e₁ e₂; rfl
      exact hgen (γ_p 0) p hγp0 (γ_φ 0) ⟨principalProj G P p, φ0⟩ hγφ0 rfl rfl
    rw [htriv_eq, trivTTStarP_symm_proj]
  refine ⟨hγΦ0, ?_⟩
  let a₀ : EG →L[ℝ] ℝ := A
  let b₀_d : EG →L[ℝ] ℝ := Bdot
  let pull_φ : ℝ → PullbackCotangent conn × (EG →L[ℝ] ℝ) :=
    fun t ↦ (TotalSpace.mk' (EB →L[ℝ] ℝ) (E := Bundle.Pullback
      (conn.principalProjContMDiffMap : ManifoldTotalSpace G P → B)
      (fun b : B ↦ TangentSpace IB b →L[ℝ] ℝ)) (γ_p t) (γ_φ t).2, a₀ + t • b₀_d)
  have hpull_md : MDifferentiableAt 𝓘(ℝ, ℝ)
      (((IB.prod IG).prod 𝓘(ℝ, EB →L[ℝ] ℝ)).prod 𝓘(ℝ, EG →L[ℝ] ℝ)) pull_φ 0 := by
    refine MDifferentiableAt.prodMk ?_ ?_
    · rw [mdifferentiableAt_totalSpace]
      exact ⟨hγp_d.mdifferentiableAt,
        ((mdifferentiableAt_totalSpace IB γ_φ).1 hγφ_d.mdifferentiableAt).2⟩
    · exact (((hasDerivAt_id (0 : ℝ)).smul_const b₀_d |>.const_add
        a₀).hasFDerivAt.hasMFDerivAt).mdifferentiableAt
  have hγΦ_eq : γ_Φ = conn.trivTStarPDiffeomorph.symm ∘ pull_φ := by
    funext t; refine CotangentBundle.ext rfl fun u ↦ ?_; rfl
  have hmdΦ : MDifferentiableAt 𝓘(ℝ, ℝ) ((IB.prod IG).prod 𝓘(ℝ, (EB × EG) →L[ℝ] ℝ)) γ_Φ 0 := by
    rw [hγΦ_eq]
    exact ((conn.trivTStarPDiffeomorph.symm.contMDiff (pull_φ 0)).mdifferentiableAt
      (by simp)).comp 0 hpull_md
  refine hasMFDerivAt_of_tangentMap_one _ hmdΦ hγΦ0 ?_
  let vel := tangentMap 𝓘(ℝ, ℝ) ((IB.prod IG).prod 𝓘(ℝ, (EB × EG) →L[ℝ] ℝ)) γ_Φ
    ⟨(0 : ℝ), (NormedSpace.fromTangentSpace (0 : ℝ)).symm 1⟩
  change vel = Φ_tot
  apply conn.trivTTStarP.injective
  rw [conn.trivTTStarP.apply_symm_apply]
  have hp_vel : (conn.trivTTStarP vel).point = p := by
    rw [trivTTStarP_point]; change (γ_Φ 0).1 = p
    rw [hγΦ0]; dsimp only [Φ_tot]; rw [trivTTStarP_symm_proj]; rfl
  have httcot_vel : (conn.trivTTStarP vel).ttcot = ⟨⟨principalProj G P p, φ0⟩, φv⟩ := by
    rw [trivTTStarP_ttcot]
    have hcot_eq : conn.cotangentHorProj =
        ((Bundle.Pullback.lift conn.principalProjContMDiffMap ∘ Prod.fst) ∘
          conn.trivTStarPDiffeomorph) := by
      funext α; rw [cotangentHorProj_apply]; rfl
    have hcot_md : MDifferentiableAt ((IB.prod IG).prod 𝓘(ℝ, (EB × EG) →L[ℝ] ℝ))
        (IB.prod 𝓘(ℝ, EB →L[ℝ] ℝ)) conn.cotangentHorProj (γ_Φ 0) := by
      rw [hcot_eq]
      exact (((Bundle.Pullback.contMDiff_lift conn.principalProjContMDiffMap
        (contMDiff_principalProj IB IG G P ∞)).comp contMDiff_fst).comp
        conn.trivTStarPDiffeomorph.contMDiff (γ_Φ 0)).mdifferentiableAt (by simp)
    have hc := tangentMap_comp_at (I := 𝓘(ℝ, ℝ))
      (I' := (IB.prod IG).prod 𝓘(ℝ, (EB × EG) →L[ℝ] ℝ)) (I'' := IB.prod 𝓘(ℝ, EB →L[ℝ] ℝ))
      (g := conn.cotangentHorProj) (f := γ_Φ)
      ⟨(0 : ℝ), (NormedSpace.fromTangentSpace (0 : ℝ)).symm 1⟩ hcot_md hmdΦ
    have hcomp_φ : conn.cotangentHorProj ∘ γ_Φ = γ_φ := by
      funext t; rw [Function.comp_apply, cotangentHorProj_apply]
      refine CotangentBundle.ext rfl fun v ↦ ?_
      exact DFunLike.congr_fun
        (conn.trivTStarP_symm_comp_horizontalLift ⟨γ_p t, (γ_φ t).2, A + t • Bdot⟩) v
    rw [← hc, hcomp_φ]
    refine TotalSpace.ext hγφ0 (heq_of_eq ?_)
    change mfderiv 𝓘(ℝ, ℝ) (IB.prod 𝓘(ℝ, EB →L[ℝ] ℝ)) γ_φ 0
      ((NormedSpace.fromTangentSpace (0 : ℝ)).symm 1) = φv
    rw [hγφ_d.mfderiv]
    change ((1 : ℝ →L[ℝ] ℝ).smulRight φv) 1 = φv
    rw [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul]
  have hcoad_vel : (conn.trivTTStarP vel).coad = A := by
    rw [trivTTStarP_coad]
    exact (conn.trivTStarP_symm_comp_rightFundamentalCLM
      ⟨γ_p 0, (γ_φ 0).2, A + (0 : ℝ) • Bdot⟩).trans (by rw [zero_smul, add_zero])
  have halg_vel : (conn.trivTTStarP vel).alg = Y := by
    rw [trivTTStarP_alg]
    have hc := mfderiv_comp_apply (0 : ℝ)
      (Bundle.mdifferentiableAt_proj (IB := IB.prod IG) (F := (EB × EG) →L[ℝ] ℝ)
        (E := fun q ↦ TangentSpace (IB.prod IG) q →L[ℝ] ℝ) (p := γ_Φ 0)) hmdΦ
      ((NormedSpace.fromTangentSpace (0 : ℝ)).symm 1)
    have hpr_eq : Bundle.TotalSpace.proj ∘ γ_Φ = γ_p := rfl
    change conn.evalLinear (γ_Φ 0).1 (mfderiv _ _ _ _ (mfderiv _ _ γ_Φ 0 _)) = Y
    rw [← hc, hpr_eq, hγp_d.mfderiv]
    let vP : EB × EG := (conn.trivTP.symm ⟨p, uB, Y⟩).2
    have hsm1 : (((1 : ℝ →L[ℝ] ℝ).smulRight vP) 1 : EB × EG) = vP := by
      rw [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul]
    have hev_p : ∀ (q₁ q₂ : ManifoldTotalSpace G P) (hq : q₁ = q₂) (w₁ w₂ : EB × EG),
        w₁ = w₂ → conn.evalLinear q₁ w₁ = conn.evalLinear q₂ w₂ := by
      rintro q₁ _ rfl w₁ _ rfl; rfl
    exact (hev_p (γ_p 0) p hγp0 _ vP hsm1).trans (conn.evalLinear_trivTP_symm ⟨p, uB, Y⟩)
  have hcoadDot_vel : (conn.trivTTStarP vel).coadDot = Bdot := by
    rw [trivTTStarP_coadDot]
    let fC : CotangentBundle (IB.prod IG) (ManifoldTotalSpace G P) → (EG →L[ℝ] ℝ) :=
      fun β ↦ β.2.comp (rightFundamentalCLM IB IG G P β.proj)
    have hfC_md : MDifferentiableAt ((IB.prod IG).prod 𝓘(ℝ, (EB × EG) →L[ℝ] ℝ))
        𝓘(ℝ, EG →L[ℝ] ℝ) fC (γ_Φ 0) :=
      ((contMDiff_snd (I := (IB.prod IG).prod 𝓘(ℝ, EB →L[ℝ] ℝ))
          (J := 𝓘(ℝ, EG →L[ℝ] ℝ))).comp
        conn.trivTStarPDiffeomorph.contMDiff (γ_Φ 0)).mdifferentiableAt (by simp)
    have hc := mfderiv_comp_apply (0 : ℝ) hfC_md hmdΦ
      ((NormedSpace.fromTangentSpace (0 : ℝ)).symm 1)
    have hfC_comp : fC ∘ γ_Φ = fun t : ℝ ↦ a₀ + t • b₀_d := by
      funext t
      exact conn.trivTStarP_symm_comp_rightFundamentalCLM
        ⟨γ_p t, (γ_φ t).2, A + t • Bdot⟩
    change (mfderiv _ 𝓘(ℝ, EG →L[ℝ] ℝ) fC (γ_Φ 0)
      (mfderiv _ _ γ_Φ 0 _) : EG →L[ℝ] ℝ) = Bdot
    rw [← hc, hfC_comp]
    have hlin : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EG →L[ℝ] ℝ)
        (fun t : ℝ ↦ a₀ + t • b₀_d) 0 ((1 : ℝ →L[ℝ] ℝ).smulRight b₀_d) :=
      (((hasDerivAt_id (0 : ℝ)).smul_const b₀_d |>.const_add
        a₀).congr_deriv (one_smul ℝ _)).hasFDerivAt.hasMFDerivAt
    rw [hlin.mfderiv]
    change ((1 : ℝ →L[ℝ] ℝ).smulRight b₀_d) 1 = Bdot
    rw [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul]
  exact TrivTangentCotangent.ext hp_vel httcot_vel hcoad_vel halg_vel hcoadDot_vel

/-- Intrinsic agreement of `tangentCotangentPairing (IB.prod IG)` with the trivialized pairing
formula `\eqref{eq:triv_ev_TT*P}` (`main.tex` L490–495). -/
theorem PrincipalConnection.tangentCotangentPairing_trivTTStarP_symm
    [IB.Boundaryless] [IG.Boundaryless]
    (conn : PrincipalConnection IB IG G P)
    (p : ManifoldTotalSpace G P)
    (φ : TangentBundle (IB.prod 𝓘(ℝ, EB →L[ℝ] ℝ)) (CotangentBundle IB B))
    (W : TangentBundle IB.tangent (TangentBundle IB B))
    (hφ : φ.1.1 = principalProj G P p)
    (hW : W.1.1 = principalProj G P p)
    (hbase_tan : tangentPiM IB φ = tangentTauM IB W)
    (A Bdot : StrongDual ℝ (GroupLieAlgebra IG G))
    (X Y Z : GroupLieAlgebra IG G) :
    tangentCotangentPairing (IB.prod IG)
      (conn.trivTTStarP.symm ⟨p, φ, hφ, A, Y, Bdot⟩)
      (conn.trivTTP.symm ⟨p, W, hW, X, Y, Z⟩) =
      tangentCotangentPairing IB φ W + A Z + Bdot X := by
  rcases φ with ⟨⟨b₁, φ0⟩, φv⟩
  rcases W with ⟨⟨b₂, w0⟩, wv⟩
  dsimp only at hφ hW; subst b₁; subst b₂
  let b₀ := principalProj G P p
  let zφ : CotangentBundle IB B := ⟨b₀, φ0⟩
  let zw : TangentBundle IB B := ⟨b₀, w0⟩
  let φ' : TangentBundle (IB.prod 𝓘(ℝ, EB →L[ℝ] ℝ)) (CotangentBundle IB B) := ⟨zφ, φv⟩
  let W' : TangentBundle IB.tangent (TangentBundle IB B) := ⟨zw, wv⟩
  let uB : TangentSpace IB b₀ :=
    (show (tangentPiM IB φ').1 = b₀ from tangentPiM_proj IB φ') ▸ (tangentPiM IB φ').2
  have huB_fst : (tangentSpaceCastModel (IB.prod 𝓘(ℝ, EB →L[ℝ] ℝ)) zφ φv).1 =
      tangentSpaceCastModel IB b₀ uB := by
    have hcast : ∀ (b₁ : B) (hb : b₁ = b₀) (x : TangentSpace IB b₁),
        tangentSpaceCastModel IB b₀ (hb ▸ x) = tangentSpaceCastModel IB b₁ x := by
      rintro b₁ rfl x; rfl
    exact (tangentPiM_snd IB φ').symm.trans
      (hcast (tangentPiM IB φ').1 (show (tangentPiM IB φ').1 = b₀ from tangentPiM_proj IB φ')
        (tangentPiM IB φ').2).symm
  have hwB_fst : (tangentSpaceCastModel IB.tangent zw wv).1 =
      tangentSpaceCastModel IB b₀ uB := by
    have h := congrArg (fun z : TangentBundle IB B ↦ tangentSpaceCastModel IB z.1 z.2)
      (hbase_tan.trans (tangentTauM_apply IB W'))
    dsimp only at h
    rw [ContinuousLinearEquiv.apply_symm_apply] at h
    exact h.symm.trans ((tangentPiM_snd IB φ').trans huB_fst)
  -- Build curve γ_p in P starting at p with base velocity uB and vertical velocity Y
  let vP : TangentSpace (IB.prod IG) p := (conn.trivTP.symm ⟨p, uB, Y⟩).2
  let γ_p : ℝ → ManifoldTotalSpace G P := fun t ↦
    (extChartAt (IB.prod IG) p).symm
      (extChartAt (IB.prod IG) p p + t • tangentSpaceCastModel (IB.prod IG) p vP)
  have hγp0 : γ_p 0 = p := by
    dsimp only [γ_p]
    rw [zero_smul, add_zero]
    exact (extChartAt (IB.prod IG) p).left_inv (mem_extChartAt_source p)
  have hγp_d : HasMFDerivAt 𝓘(ℝ, ℝ) (IB.prod IG) γ_p 0 ((1 : ℝ →L[ℝ] ℝ).smulRight vP) := by
    have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EB × EG)
        (fun t : ℝ ↦ extChartAt (IB.prod IG) p p + t • tangentSpaceCastModel (IB.prod IG) p vP) 0
        ((1 : ℝ →L[ℝ] ℝ).smulRight (tangentSpaceCastModel (IB.prod IG) p vP)) :=
      (((hasDerivAt_id (0 : ℝ)).smul_const (tangentSpaceCastModel (IB.prod IG) p vP)
        |>.const_add (extChartAt (IB.prod IG) p p)).congr_deriv
          (one_smul ℝ _)).hasFDerivAt.hasMFDerivAt
    have h2 : HasMFDerivAt 𝓘(ℝ, EB × EG) (IB.prod IG) (extChartAt (IB.prod IG) p).symm
        (extChartAt (IB.prod IG) p p)
        (tangentSpaceCastModel (IB.prod IG) p).symm.toContinuousLinearMap := by
      have hm := mdifferentiableWithinAt_extChartAt_symm (I := IB.prod IG) (mem_extChartAt_target p)
      rw [ModelWithCorners.range_eq_univ (IB.prod IG), mdifferentiableWithinAt_univ] at hm
      have hinv := TangentBundle.symmL_trivializationAt (I := IB.prod IG)
        (mem_chart_source (ModelProd HB HG) p)
      rw [ModelWithCorners.range_eq_univ (IB.prod IG), mfderivWithin_univ] at hinv
      have hEq : mfderiv 𝓘(ℝ, EB × EG) (IB.prod IG) (extChartAt (IB.prod IG) p).symm
          (extChartAt (IB.prod IG) p p) =
          (tangentSpaceCastModel (IB.prod IG) p).symm.toContinuousLinearMap := by
        rw [← hinv]; ext u; exact TauCeti.Manifold.symmL_trivializationAt_self p u
      exact hEq ▸ hm.hasMFDerivAt
    have h2' : HasMFDerivAt 𝓘(ℝ, EB × EG) (IB.prod IG) (extChartAt (IB.prod IG) p).symm
        (extChartAt (IB.prod IG) p p + (0 : ℝ) • tangentSpaceCastModel (IB.prod IG) p vP)
        (tangentSpaceCastModel (IB.prod IG) p).symm.toContinuousLinearMap := by
      rwa [zero_smul, add_zero]
    have hcomp_eq : (tangentSpaceCastModel (IB.prod IG) p).symm.toContinuousLinearMap ∘SL
        ((1 : ℝ →L[ℝ] ℝ).smulRight (tangentSpaceCastModel (IB.prod IG) p vP)) =
        (1 : ℝ →L[ℝ] ℝ).smulRight vP := by ext; simp
    exact hcomp_eq ▸ (h2'.comp (0 : ℝ) h1)
  -- Base curve γ_b(t) := principalProj G P (γ_p t) satisfies γ_b 0 = b₀ and γ_b'(0) = uB
  let γ_b : ℝ → B := fun t ↦ principalProj G P (γ_p t)
  have hγb0 : γ_b 0 = b₀ := congrArg (principalProj G P) hγp0
  have hγb_d : HasMFDerivAt 𝓘(ℝ, ℝ) IB γ_b 0 ((1 : ℝ →L[ℝ] ℝ).smulRight uB) := by
    have hp_mf : HasMFDerivAt (IB.prod IG) IB (principalProj G P) (γ_p 0)
        (mfderiv (IB.prod IG) IB (principalProj G P) p) := hγp0.symm ▸
      ((contMDiff_principalProj IB IG G P ∞ p).mdifferentiableAt (by simp)).hasMFDerivAt
    have hEq : (mfderiv (IB.prod IG) IB (principalProj G P) p).comp
        ((1 : ℝ →L[ℝ] ℝ).smulRight vP) = (1 : ℝ →L[ℝ] ℝ).smulRight uB := by
      ext
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
        one_apply_eq_self, one_smul]
      exact conn.mfderiv_principalProj_trivTP_symm ⟨p, uB, Y⟩
    exact hEq ▸ (hp_mf.comp (0 : ℝ) hγp_d)
  have hγb_chart : HasDerivAt (fun t ↦ extChartAt IB b₀ (γ_b t))
      (tangentSpaceCastModel IB b₀ uB) 0 := by
    have hc := ((ContinuousLinearMap.id ℝ EB).hasFDerivAt.comp (0 : ℝ)
      ((mdifferentiableAt_extChartAt (I := IB) (x := b₀)
        (by rw [hγb0]; exact mem_chart_source HB b₀)).hasMFDerivAt.comp (0 : ℝ)
          hγb_d).hasFDerivAt).hasDerivAt
    refine hc.congr_deriv ?_
    rw [hγb0]
    change mfderiv IB 𝓘(ℝ, EB) (extChartAt IB b₀) b₀ ((1 : ℝ) • uB) = _
    rw [one_smul]
    have ht := DFunLike.congr_fun
      (TangentBundle.continuousLinearMapAt_trivializationAt (I := IB) (mem_chart_source HB b₀)) uB
    rw [(trivializationAt EB (TangentSpace IB) b₀).continuousLinearMapAt_apply_of_mem (R := ℝ)
      (FiberBundle.mem_baseSet_trivializationAt _ _ _),
      ← (trivializationAt EB (TangentSpace IB) b₀).continuousLinearMapAt_apply_of_mem (R := ℝ)
      (FiberBundle.mem_baseSet_trivializationAt _ _ _),
      TauCeti.Manifold.continuousLinearMapAt_trivializationAt_self] at ht
    exact ht.symm
  -- Curves γ_φ in T^*B and γ_V in TB over γ_b(t)
  let eCot := trivializationAt (EB →L[ℝ] ℝ) (fun b : B ↦ TangentSpace IB b →L[ℝ] ℝ) b₀
  let eTan := trivializationAt EB (TangentSpace IB) b₀
  let φ0_m : EB →L[ℝ] ℝ := (eCot zφ).2
  let dφ_m : EB →L[ℝ] ℝ := (tangentSpaceCastModel (IB.prod 𝓘(ℝ, EB →L[ℝ] ℝ)) zφ φv).2
  let w0_m : EB := (eTan zw).2
  let dw_m : EB := (tangentSpaceCastModel IB.tangent zw wv).2
  let γ_φ : ℝ → CotangentBundle IB B :=
    fun t ↦ ⟨γ_b t, eCot.symm (γ_b t) (φ0_m + t • dφ_m)⟩
  let γ_V : ℝ → TangentBundle IB B :=
    fun t ↦ ⟨γ_b t, eTan.symm (γ_b t) (w0_m + t • dw_m)⟩
  have hγφ0 : γ_φ 0 = zφ := by
    refine TotalSpace.ext hγb0 (heq_of_eq ?_)
    dsimp only [γ_φ, φ0_m, zφ]; rw [hγb0, zero_smul, add_zero]
    exact eCot.symm_apply_apply_mk (FiberBundle.mem_baseSet_trivializationAt' b₀) φ0
  have hγV0 : γ_V 0 = zw := by
    refine TotalSpace.ext hγb0 (heq_of_eq ?_)
    dsimp only [γ_V, w0_m, zw]; rw [hγb0, zero_smul, add_zero]
    exact eTan.symm_apply_apply_mk (FiberBundle.mem_baseSet_trivializationAt' b₀) w0
  have hγφ_d : HasMFDerivAt 𝓘(ℝ, ℝ) (IB.prod 𝓘(ℝ, EB →L[ℝ] ℝ)) γ_φ 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight φv) := by
    have hmem : ∀ᶠ t in 𝓝 (0 : ℝ), γ_b t ∈ eCot.baseSet :=
      hγb_d.continuousAt.preimage_mem_nhds
        (eCot.open_baseSet.mem_nhds (hγb0 ▸ FiberBundle.mem_baseSet_trivializationAt' b₀))
    have hev : (fun r ↦ (trivializationAt (EB →L[ℝ] ℝ) (fun b : B ↦ TangentSpace IB b →L[ℝ] ℝ)
        (γ_φ 0).proj (γ_φ r)).2) =ᶠ[𝓝 0] fun r ↦ φ0_m + r • dφ_m := by
      filter_upwards [hmem] with r hr
      dsimp only [γ_φ]
      rw [hγb0]; exact congrArg Prod.snd (eCot.apply_mk_symm hr _)
    have hd_fib : HasDerivAt (fun r ↦ (trivializationAt (EB →L[ℝ] ℝ)
        (fun b : B ↦ TangentSpace IB b →L[ℝ] ℝ) (γ_φ 0).proj (γ_φ r)).2) dφ_m 0 :=
      ((((hasDerivAt_id (0 : ℝ)).smul_const dφ_m |>.const_add φ0_m).congr_deriv
        (one_smul ℝ dφ_m)).congr_of_eventuallyEq hev)
    have hd_base : HasDerivAt (fun r ↦ extChartAt IB (γ_φ 0).proj (γ_φ r).proj)
        (tangentSpaceCastModel (IB.prod 𝓘(ℝ, EB →L[ℝ] ℝ)) zφ φv).1 0 := by
      change HasDerivAt (fun r ↦ extChartAt IB (γ_b 0) (γ_b r)) _ 0
      rw [hγb0, huB_fst]; exact hγb_chart
    exact (TauCeti.Manifold.hasMFDerivAt_totalSpace_curve_iff (IB := IB) (F := EB →L[ℝ] ℝ)
      (V := fun b : B ↦ TangentSpace IB b →L[ℝ] ℝ)
      (a := (tangentSpaceCastModel (IB.prod 𝓘(ℝ, EB →L[ℝ] ℝ)) zφ φv).1)
      (b := dφ_m)).2
      ⟨(FiberBundle.continuousAt_totalSpace _ γ_φ).2 ⟨hγb_d.continuousAt, hd_fib.continuousAt⟩,
        hd_base, hd_fib⟩
  have hγV_d : HasMFDerivAt 𝓘(ℝ, ℝ) IB.tangent γ_V 0 ((1 : ℝ →L[ℝ] ℝ).smulRight wv) := by
    have hmem : ∀ᶠ t in 𝓝 (0 : ℝ), γ_b t ∈ eTan.baseSet :=
      hγb_d.continuousAt.preimage_mem_nhds
        (eTan.open_baseSet.mem_nhds (hγb0 ▸ FiberBundle.mem_baseSet_trivializationAt' b₀))
    have hev : (fun r ↦ (trivializationAt EB (TangentSpace IB) (γ_V 0).proj (γ_V r)).2) =ᶠ[𝓝 0]
        fun r ↦ w0_m + r • dw_m := by
      filter_upwards [hmem] with r hr
      change (trivializationAt _ _ (γ_b 0) ⟨γ_b r, eTan.symm (γ_b r) (w0_m + r • dw_m)⟩).2 = _
      rw [hγb0]; exact congrArg Prod.snd (eTan.apply_mk_symm hr _)
    have hd_fib : HasDerivAt (fun r ↦ (trivializationAt EB (TangentSpace IB) (γ_V 0).proj
        (γ_V r)).2) dw_m 0 :=
      ((((hasDerivAt_id (0 : ℝ)).smul_const dw_m |>.const_add w0_m).congr_deriv
        (one_smul ℝ dw_m)).congr_of_eventuallyEq hev)
    have hd_base : HasDerivAt (fun r ↦ extChartAt IB (γ_V 0).proj (γ_V r).proj)
        (tangentSpaceCastModel IB.tangent zw wv).1 0 := by
      change HasDerivAt (fun r ↦ extChartAt IB (γ_b 0) (γ_b r)) _ 0
      rw [hγb0, hwB_fst]; exact hγb_chart
    exact (TauCeti.Manifold.hasMFDerivAt_totalSpace_curve_iff (IB := IB) (F := EB)
      (V := TangentSpace IB)
      (a := (tangentSpaceCastModel IB.tangent zw wv).1) (b := dw_m)).2
      ⟨(FiberBundle.continuousAt_totalSpace _ γ_V).2 ⟨hγb_d.continuousAt, hd_fib.continuousAt⟩,
        hd_base, hd_fib⟩
  -- Derivative of base pairing
  have hd_base_pair := hasDerivAt_tangentCotangentPairing IB φ' W'
    γ_φ γ_V (fun _ ↦ rfl) hγφ0 hγV0 hγφ_d hγV_d
  -- Curves γ_Φ in T^*P and γ_W in TP
  let γ_Φ : ℝ → CotangentBundle (IB.prod IG) (ManifoldTotalSpace G P) :=
    fun t ↦ conn.trivTStarP.symm ⟨γ_p t, (γ_φ t).2, A + t • Bdot⟩
  let γ_W : ℝ → TangentBundle (IB.prod IG) (ManifoldTotalSpace G P) :=
    fun t ↦ conn.trivTP.symm ⟨γ_p t, (γ_V t).2, X + t • Z⟩
  have hRHS := conn.hasDerivAt_trivTTStarP_pairing γ_p γ_φ γ_V (fun _ ↦ rfl) hd_base_pair
    (fun _ ↦ rfl) A Bdot X Z
  -- Show γ_Φ and γ_W represent `trivTTStarP.symm ...` and `trivTTP.symm ...`
  let Φ_tot := conn.trivTTStarP.symm ⟨p, φ', rfl, A, Y, Bdot⟩
  let W_tot := conn.trivTTP.symm ⟨p, W', rfl, X, Y, Z⟩
  obtain ⟨hγΦ0, hγΦ_d⟩ := conn.hasMFDerivAt_curve_trivTStarP_symm p uB Y φ0 φv A Bdot
    hγp0 hγp_d (fun t ↦ (γ_φ t).2) hγφ0 hγφ_d
  have hγW0 : γ_W 0 = W_tot.1 := by
    dsimp only [γ_W, W_tot]
    have h0 : X + (0 : ℝ) • Z = X := by rw [zero_smul, add_zero]
    rw [h0]
    have htriv_eq : (⟨γ_p 0, (γ_V 0).2, X⟩ : TrivTangent IB IG G P) = ⟨p, w0, X⟩ := by
      have hgen : ∀ (q₁ q₂ : ManifoldTotalSpace G P) (hq : q₁ = q₂)
          (z₁ z₂ : TangentBundle IB B) (hz : z₁ = z₂)
          (e₁ : z₁.1 = principalProj G P q₁) (e₂ : z₂.1 = principalProj G P q₂),
          (⟨q₁, e₁ ▸ z₁.2, X⟩ : TrivTangent IB IG G P) = ⟨q₂, e₂ ▸ z₂.2, X⟩ := by
        rintro q₁ _ rfl ⟨_, _⟩ _ rfl e₁ e₂; cases Subsingleton.elim e₁ e₂; rfl
      exact hgen (γ_p 0) p hγp0 (γ_V 0) zw hγV0 rfl rfl
    rw [htriv_eq, trivTTP_symm_proj]
  have hev_p : ∀ (q₁ q₂ : ManifoldTotalSpace G P) (hq : q₁ = q₂) (w : EB × EG),
      conn.evalLinear q₁ w = conn.evalLinear q₂ w := by rintro q₁ _ rfl w; rfl
  -- Differentiability of γ_W = trivTPDiffeomorph.symm ∘ (pullback_V, X + t • Z)
  have hγW_d : HasMFDerivAt 𝓘(ℝ, ℝ) (IB.prod IG).tangent γ_W 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight W_tot.2) := by
    let x₀ : EG := X; let z₀ : EG := Z
    let pull_V : ℝ → PullbackTangent conn × EG :=
      fun t ↦ (TotalSpace.mk' EB (E := Bundle.Pullback
        (conn.principalProjContMDiffMap : ManifoldTotalSpace G P → B) (TangentSpace IB))
        (γ_p t) (γ_V t).2, x₀ + t • z₀)
    have hpull_md : MDifferentiableAt 𝓘(ℝ, ℝ)
        (((IB.prod IG).prod 𝓘(ℝ, EB)).prod 𝓘(ℝ, EG)) pull_V 0 := by
      refine MDifferentiableAt.prodMk ?_ ?_
      · rw [mdifferentiableAt_totalSpace]
        exact ⟨hγp_d.mdifferentiableAt,
          ((mdifferentiableAt_totalSpace IB γ_V).1 hγV_d.mdifferentiableAt).2⟩
      · exact (((hasDerivAt_id (0 : ℝ)).smul_const z₀ |>.const_add x₀).hasFDerivAt.hasMFDerivAt
          |>.mdifferentiableAt)
    have hγW_eq : γ_W = conn.trivTPDiffeomorph.symm ∘ pull_V := by
      funext t; refine TotalSpace.ext rfl (heq_of_eq ?_)
      change _ = conn.horizontalLift (γ_p t) (γ_V t).2 +
        rightFundamentalCLM IB IG G P (γ_p t) (X + t • Z)
      rw [rightFundamentalCLM_apply]; rfl
    have hmdW : MDifferentiableAt 𝓘(ℝ, ℝ) (IB.prod IG).tangent γ_W 0 := by
      rw [hγW_eq]
      exact ((conn.trivTPDiffeomorph.symm.contMDiff (pull_V 0)).mdifferentiableAt
        (by simp)).comp 0 hpull_md
    refine hasMFDerivAt_of_tangentMap_one _ hmdW hγW0 ?_
    let vel := tangentMap 𝓘(ℝ, ℝ) (IB.prod IG).tangent γ_W
      ⟨(0 : ℝ), (NormedSpace.fromTangentSpace (0 : ℝ)).symm 1⟩
    change vel = W_tot
    apply conn.trivTTP.injective
    rw [conn.trivTTP.apply_symm_apply]
    have hp_vel : (conn.trivTTP vel).point = p := by
      rw [trivTTP_point]; change (γ_W 0).1 = p
      rw [hγW0]; dsimp only [W_tot]; rw [trivTTP_symm_proj]; rfl
    have httang_vel : (conn.trivTTP vel).ttang = W' := by
      rw [trivTTP_ttang]
      have hc := tangentMap_comp_at (I := 𝓘(ℝ, ℝ)) (I' := (IB.prod IG).tangent)
        (I'' := IB.tangent) ⟨(0 : ℝ), (NormedSpace.fromTangentSpace (0 : ℝ)).symm 1⟩
        (((contMDiff_principalProj IB IG G P ∞).contMDiff_tangentMap
          (n := ∞) (m := ∞) (by simp) (γ_W 0)).mdifferentiableAt (by simp)) hmdW
      have hcomp_V : tangentMap (IB.prod IG) IB (principalProj G P) ∘ γ_W = γ_V := by
        funext t; refine TotalSpace.ext rfl (heq_of_eq ?_)
        exact conn.mfderiv_principalProj_trivTP_symm ⟨γ_p t, (γ_V t).2, X + t • Z⟩
      rw [← hc, hcomp_V]
      refine TotalSpace.ext hγV0 (heq_of_eq ?_)
      change mfderiv 𝓘(ℝ, ℝ) IB.tangent γ_V 0
        ((NormedSpace.fromTangentSpace (0 : ℝ)).symm 1) = wv
      rw [hγV_d.mfderiv]
      change ((1 : ℝ →L[ℝ] ℝ).smulRight wv) 1 = wv
      rw [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul]
    have halg1_vel : (conn.trivTTP vel).alg₁ = X := by
      rw [trivTTP_alg₁]
      exact (conn.evalLinear_trivTP_symm ⟨γ_p 0, (γ_V 0).2, X + (0 : ℝ) • Z⟩).trans
        (by rw [zero_smul, add_zero])
    have halg2_vel : (conn.trivTTP vel).alg₂ = Y := by
      rw [trivTTP_alg₂]
      have hc := mfderiv_comp_apply (0 : ℝ)
        (Bundle.mdifferentiableAt_proj (IB := IB.prod IG) (F := EB × EG)
          (E := TangentSpace (IB.prod IG)) (p := γ_W 0)) hmdW
        ((NormedSpace.fromTangentSpace (0 : ℝ)).symm 1)
      have hpr_eq : Bundle.TotalSpace.proj ∘ γ_W = γ_p := rfl
      change conn.evalLinear (γ_W 0).1
        (mfderiv _ _ _ _ (mfderiv _ _ γ_W 0 _)) = Y
      rw [← hc, hpr_eq, hγp_d.mfderiv]
      change conn.evalLinear (γ_p 0) (((1 : ℝ →L[ℝ] ℝ).smulRight vP) 1) = Y
      rw [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul]
      exact (hev_p (γ_p 0) p hγp0 vP).trans (conn.evalLinear_trivTP_symm ⟨p, uB, Y⟩)
    have halg3_vel : (conn.trivTTP vel).alg₃ = Z := by
      rw [trivTTP_alg₃]
      let fω : TangentBundle (IB.prod IG) (ManifoldTotalSpace G P) → EG :=
        fun z ↦ conn.evalLinear z.1 z.2
      have hfω_md : MDifferentiableAt (IB.prod IG).tangent 𝓘(ℝ, EG) fω (γ_W 0) :=
        ((contMDiff_snd (I := (IB.prod IG).prod 𝓘(ℝ, EB)) (J := 𝓘(ℝ, EG))).comp
          conn.trivTPDiffeomorph.contMDiff (γ_W 0)).mdifferentiableAt (by simp)
      have hc := mfderiv_comp_apply (0 : ℝ) hfω_md hmdW
        ((NormedSpace.fromTangentSpace (0 : ℝ)).symm 1)
      have hfω_comp : fω ∘ γ_W = fun t : ℝ ↦ x₀ + t • z₀ := by
        funext t
        exact conn.evalLinear_trivTP_symm ⟨γ_p t, (γ_V t).2, X + t • Z⟩
      change (mfderiv _ 𝓘(ℝ, EG) fω (γ_W 0) (mfderiv _ _ γ_W 0 _) : EG) = z₀
      rw [← hc, hfω_comp]
      have hlin : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EG) (fun t : ℝ ↦ x₀ + t • z₀) 0
          ((1 : ℝ →L[ℝ] ℝ).smulRight z₀) :=
        (((hasDerivAt_id (0 : ℝ)).smul_const z₀ |>.const_add x₀).congr_deriv
          (one_smul ℝ _)).hasFDerivAt.hasMFDerivAt
      rw [hlin.mfderiv]
      change ((1 : ℝ →L[ℝ] ℝ).smulRight z₀) 1 = z₀
      rw [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul]
    exact TrivDoubleTangent.ext hp_vel httang_vel halg1_vel halg2_vel halg3_vel
  have hLHS := hasDerivAt_tangentCotangentPairing (IB.prod IG) Φ_tot W_tot γ_Φ γ_W
    (fun _ ↦ rfl) hγΦ0 hγW0 hγΦ_d hγW_d
  exact hLHS.unique hRHS

/-- **Conjugacy of `α_P` and `α̃_P` (`\eqref{eq:triv_alpha}`, `main.tex` L546–584)**:
`i_{T^*TP}(α_P(Φ)) = α̃_P(i_{TT^*P}(Φ))`. -/
theorem PrincipalConnection.trivTStarTP_tulczyjewAlpha_eq_trivAlphaP
    [CompleteSpace EB] [FiniteDimensional ℝ EG] [IB.Boundaryless] [IG.Boundaryless]
    (conn : PrincipalConnection IB IG G P)
    (Φ : TangentBundle ((IB.prod IG).prod 𝓘(ℝ, (EB × EG) →L[ℝ] ℝ))
      (CotangentBundle (IB.prod IG) (ManifoldTotalSpace G P))) :
    conn.trivTStarTP (tulczyjewAlpha (IB.prod IG) Φ) =
      conn.trivAlphaP (conn.trivTTStarP Φ) := by
  let : CompleteSpace EG := FiniteDimensional.completeSpace ℝ EG
  set q := conn.trivTTStarP Φ
  have hΦ_eq : Φ = conn.trivTTStarP.symm q := (conn.trivTTStarP.symm_apply_apply Φ).symm
  rcases q with ⟨p, ⟨⟨b, φ0⟩, φv⟩, hbase, A, Y, Bdot⟩
  dsimp only at hbase; subst b
  let b₀ := principalProj G P p
  let φ : TangentBundle (IB.prod 𝓘(ℝ, EB →L[ℝ] ℝ)) (CotangentBundle IB B) := ⟨⟨b₀, φ0⟩, φv⟩
  let uB : TangentSpace IB b₀ :=
    (show (tangentPiM IB φ).1 = b₀ from tangentPiM_proj IB φ) ▸ (tangentPiM IB φ).2
  have huB_tp : tangentPiM IB φ = ⟨b₀, uB⟩ := by
    have hgen : ∀ (z : TangentBundle IB B) (b₁ : B) (hz : z.1 = b₁), z = ⟨b₁, hz ▸ z.2⟩ := by
      rintro ⟨_, _⟩ _ rfl; rfl
    exact hgen (tangentPiM IB φ) b₀ (show (tangentPiM IB φ).1 = b₀ from tangentPiM_proj IB φ)
  have hbase_P : (tulczyjewAlpha (IB.prod IG) Φ).1 = conn.trivTP.symm ⟨p, uB, Y⟩ := by
    rw [tulczyjewAlpha_proj, hΦ_eq]
    apply conn.trivTP.injective
    rw [conn.trivTP.apply_symm_apply]
    refine (conn.trivTP_tangentPiM_eq ⟨p, φ, rfl, A, Y, Bdot⟩).trans ?_
    refine TrivTangent.ext rfl ((tangentSpaceCastModel IB b₀).injective ?_) rfl
    have hcast : ∀ (b₁ : B) (hb : b₁ = b₀) (x : TangentSpace IB b₁),
        tangentSpaceCastModel IB b₀ (hb ▸ x) = tangentSpaceCastModel IB b₁ x := by
      rintro b₁ rfl x; rfl
    exact (hcast (tangentPiM IB φ).1
      (show (tangentPiM IB φ).1 = b₀ from tangentPiM_proj IB φ) (tangentPiM IB φ).2).symm
  set lhs := conn.trivTStarTP (tulczyjewAlpha (IB.prod IG) Φ)
  set rhs := conn.trivAlphaP ⟨p, φ, rfl, A, Y, Bdot⟩
  have hlhs_symm : conn.trivTStarTP.symm lhs = tulczyjewAlpha (IB.prod IG) Φ :=
    conn.trivTStarTP.symm_apply_apply _
  have hlhs_pt : lhs.point = p := by dsimp only [lhs]; rw [trivTStarTP_point, hbase_P]; rfl
  have hlhs_alg : lhs.alg = Y := by
    dsimp only [lhs]; rw [trivTStarTP_alg, hbase_P]; exact conn.evalLinear_trivTP_symm ⟨p, uB, Y⟩
  have hlhs_cot1 : lhs.cotang.1 = ⟨b₀, uB⟩ := by
    dsimp only [lhs]; rw [trivTStarTP_cotang_fst, hbase_P]
    exact TotalSpace.ext rfl (heq_of_eq (conn.mfderiv_principalProj_trivTP_symm ⟨p, uB, Y⟩))
  rcases lhs with ⟨pL, ⟨zL, ρL⟩, hbL, YL, C1L, C2L⟩
  dsimp only at hlhs_pt hlhs_alg hlhs_cot1; subst pL; subst YL; subst zL
  have hbL' : hbL = rfl := Subsingleton.elim _ _; subst hbL'
  have hrhs_proj : (⟨b₀, uB⟩ : TangentBundle IB B) = rhs.cotang.1 := by
    dsimp only [rhs]; rw [trivAlphaP_cotang, cotangentTangentCoreAdd_proj, tulczyjewAlpha_proj,
      huB_tp]
  have hpair_eq (V : TangentSpace IB.tangent (⟨b₀, uB⟩ : TangentBundle IB B))
      (X Z : GroupLieAlgebra IG G) :
      ρL V + C1L X + C2L Z = rhs.cotang.2 (hrhs_proj ▸ V) + rhs.coad₁ X + rhs.coad₂ Z := by
    let wtilde : TrivDoubleTangent IB IG G P := ⟨p, ⟨⟨b₀, uB⟩, V⟩, rfl, Y, X, Z⟩
    let w := conn.trivTTP.symm wtilde
    have hw1 : w.1 = (tulczyjewAlpha (IB.prod IG) Φ).1 := by
      dsimp only [w]; rw [trivTTP_symm_proj, hbase_P]
    have hL1 := conn.trivTStarTP_pairing p uB ρL V Y X Z C1L C2L
    change (conn.trivTStarTP.symm ⟨p, ⟨⟨b₀, uB⟩, ρL⟩, rfl, Y, C1L, C2L⟩).2 w.2 = _ at hL1
    rw [hlhs_symm] at hL1
    have hL2 : (tulczyjewAlpha (IB.prod IG) Φ).2 (hw1 ▸ w.2) = ρL V + C1L X + C2L Z := by
      have hgen : ∀ (z₁ z₂ : TangentBundle (IB.prod IG) (ManifoldTotalSpace G P)) (h : z₁ = z₂)
          (f : TangentSpace (IB.prod IG).tangent z₂ →L[ℝ] ℝ)
          (u : TangentSpace (IB.prod IG).tangent z₁), f (h ▸ u) = f u := by rintro z₁ _ rfl f u; rfl
      rw [hgen _ _ hw1 (tulczyjewAlpha (IB.prod IG) Φ).2 w.2]; exact hL1
    have hα_pair := tulczyjewAlpha_pairing (IB.prod IG) Φ (hw1 ▸ w.2)
    have hw_mk : (⟨(tulczyjewAlpha (IB.prod IG) Φ).1, hw1 ▸ w.2⟩ :
        TangentBundle (IB.prod IG).tangent
          (TangentBundle (IB.prod IG) (ManifoldTotalSpace G P))) = w := by
      have hgen : ∀ (x : TangentBundle (IB.prod IG).tangent
          (TangentBundle (IB.prod IG) (ManifoldTotalSpace G P)))
          (z : TangentBundle (IB.prod IG) (ManifoldTotalSpace G P)) (hz : x.1 = z),
          (⟨z, hz ▸ x.2⟩ : TangentBundle (IB.prod IG).tangent _) = x := by rintro ⟨_, _⟩ _ rfl; rfl
      exact hgen w _ hw1
    rw [hw_mk, hL2] at hα_pair
    have hflip : canonicalFlip (IB.prod IG) w = conn.trivTTP.symm (conn.trivKappaP wtilde) := by
      apply conn.trivTTP.injective
      rw [conn.trivTTP.apply_symm_apply, conn.trivTTP_canonicalFlip_eq_trivKappaP,
        conn.trivTTP.apply_symm_apply]
    rw [hflip, hΦ_eq] at hα_pair
    have hbase_tan : tangentPiM IB φ = tangentTauM IB (conn.trivKappaP wtilde).ttang := by
      change tangentPiM IB φ = tangentTauM IB (canonicalFlip IB ⟨⟨b₀, uB⟩, V⟩)
      rw [tangentTauM_canonicalFlip, tauTM_apply, huB_tp]
    have hpair_triv := conn.tangentCotangentPairing_trivTTStarP_symm p φ
      (conn.trivKappaP wtilde).ttang rfl (conn.trivKappaP wtilde).base_eq hbase_tan
      A Bdot (conn.trivKappaP wtilde).alg₁ Y (conn.trivKappaP wtilde).alg₃
    have hκ_eq : (⟨p, (conn.trivKappaP wtilde).ttang, (conn.trivKappaP wtilde).base_eq,
        (conn.trivKappaP wtilde).alg₁, Y, (conn.trivKappaP wtilde).alg₃⟩ :
        TrivDoubleTangent IB IG G P) = conn.trivKappaP wtilde := by ext <;> rfl
    rw [hκ_eq] at hpair_triv
    have hR := conn.trivAlphaP_pairing p φ rfl (huB_tp.symm ▸ V) A Bdot Y X Z
    have hR_eval : rhs.cotang.2 (hrhs_proj ▸ V) + rhs.coad₁ X + rhs.coad₂ Z =
        tangentCotangentPairing IB φ (conn.trivKappaP wtilde).ttang +
          A (conn.trivKappaP wtilde).alg₃ + Bdot (conn.trivKappaP wtilde).alg₁ := by
      have hwtilde_eq : (⟨p, ⟨tangentPiM IB φ, huB_tp.symm ▸ V⟩,
          (tangentPiM_proj IB φ).trans rfl, Y, X, Z⟩ : TrivDoubleTangent IB IG G P) = wtilde := by
        refine TrivDoubleTangent.ext rfl ?_ rfl rfl rfl
        have hgen : ∀ (z₁ z₂ : TangentBundle IB B) (hz : z₁ = z₂) (v : TangentSpace IB.tangent z₂),
            (⟨z₁, hz.symm ▸ v⟩ : TangentBundle IB.tangent (TangentBundle IB B)) = ⟨z₂, v⟩ := by
          rintro z₁ _ rfl v; rfl
        exact hgen (tangentPiM IB φ) ⟨b₀, uB⟩ huB_tp V
      dsimp only at hR
      rw [hwtilde_eq] at hR
      refine Eq.trans ?_ hR
      congr 2
    exact hα_pair.trans (hpair_triv.trans hR_eval.symm)
  have hz0 : (hrhs_proj ▸ (0 : TangentSpace IB.tangent (⟨b₀, uB⟩ : TangentBundle IB B)) :
      TangentSpace IB.tangent rhs.cotang.1) = 0 := by
    have hgen : ∀ (z₁ z₂ : TangentBundle IB B) (hz : z₁ = z₂),
        (hz ▸ (0 : TangentSpace IB.tangent z₁) : TangentSpace IB.tangent z₂) = 0 := by
      rintro z₁ _ rfl; rfl
    exact hgen _ _ hrhs_proj
  refine TrivCotangentTangent.ext rfl (CotangentBundle.ext hrhs_proj fun V ↦ ?_) rfl ?_ ?_
  · simpa only [map_zero, add_zero] using hpair_eq V 0 0
  · ext X; have h0 := hpair_eq 0 X 0; rw [hz0] at h0
    simpa only [map_zero, zero_add, add_zero] using h0
  · ext Z; have h0 := hpair_eq 0 0 Z; rw [hz0] at h0
    simpa only [map_zero, zero_add] using h0

/-! ### Section 4.10: Trivialized Dufour canonical isomorphism `γ̃_{TP}` -/

/-- Trivialized Dufour canonical isomorphism `γ̃_{TP}` (`\eqref{eq:triv_canonical_iso}`,
`main.tex` L637–638): `(p, φ, B, A, X) ↦ (p, γ_{TB}(φ), X, -A, B)`. -/
@[expose] def PrincipalConnection.trivGammaTP [FiniteDimensional ℝ EB]
    (_ : PrincipalConnection IB IG G P)
    (q : TrivDoubleCotangent IB IG G P) : TrivCotangentTangent IB IG G P where
  point := q.point
  cotang := dufourGamma IB q.cotcot
  base_eq := by
    rw [dufourGamma_def, tulczyjewAlpha_proj, tangentPiM_proj, tulczyjewBetaInv_proj]
    exact q.base_eq
  alg := q.alg
  coad₁ := -q.coad₂
  coad₂ := q.coad₁

/-- Inverse trivialized Dufour isomorphism `γ̃_{TP}⁻¹`:
`(p, ψ, X, C, B) ↦ (p, γ_{TB}⁻¹(ψ), B, -C, X)`. -/
@[expose] def PrincipalConnection.trivGammaTPInv
    (_ : PrincipalConnection IB IG G P)
    (r : TrivCotangentTangent IB IG G P) : TrivDoubleCotangent IB IG G P where
  point := r.point
  cotcot := dufourGammaInv IB r.cotang
  base_eq := by
    rw [dufourGammaInv_def, tulczyjewBeta_proj, tulczyjewAlphaInv_proj, xiTStarM_proj]
    exact r.base_eq
  coad₁ := r.coad₂
  coad₂ := -r.coad₁
  alg := r.alg

@[simp] theorem PrincipalConnection.trivGammaTP_left_inv [FiniteDimensional ℝ EB]
    (conn : PrincipalConnection IB IG G P) (q : TrivDoubleCotangent IB IG G P) :
    conn.trivGammaTPInv (conn.trivGammaTP q) = q := by
  rcases q with ⟨p, f, hbase, B', A, X⟩
  exact TrivDoubleCotangent.ext rfl (dufourGamma_left_inv IB f) rfl (neg_neg A) rfl

@[simp] theorem PrincipalConnection.trivGammaTP_right_inv [FiniteDimensional ℝ EB]
    (conn : PrincipalConnection IB IG G P) (r : TrivCotangentTangent IB IG G P) :
    conn.trivGammaTP (conn.trivGammaTPInv r) = r := by
  rcases r with ⟨p, ψ, hbase, X, C, B'⟩
  exact TrivCotangentTangent.ext rfl (dufourGamma_right_inv IB ψ) rfl (neg_neg C) rfl

/-- `γ̃_{TP}` packaged as an equivalence `TrivDoubleCotangent ≃ TrivCotangentTangent`. -/
def PrincipalConnection.trivGammaTPEquiv [FiniteDimensional ℝ EB]
    (conn : PrincipalConnection IB IG G P) :
    TrivDoubleCotangent IB IG G P ≃ TrivCotangentTangent IB IG G P where
  toFun := conn.trivGammaTP
  invFun := conn.trivGammaTPInv
  left_inv := conn.trivGammaTP_left_inv
  right_inv := conn.trivGammaTP_right_inv

/-- **Generating-function characterization of `γ̃_{TP}` (`\eqref{eq:generating_of_submanifold}`,
`main.tex` L611–639)**: `(p, ψ, Y, C, D) = γ̃_{TP}(p, φ, B, A, X)` iff for all compatible
`(f, u) ∈ T(T^*B) ×_{TB} T(TB)` and `(Z, δB, δY) ∈ 𝔤 × 𝔤^* × 𝔤`,
`⟨φ, f⟩ + ⟨A, Z⟩ + ⟨δB, X⟩ + ⟨ψ, u⟩ + ⟨C, Z⟩ + ⟨D, δY⟩ = ⟨⟨f, u⟩⟩ + ⟨δB, Y⟩ + ⟨B, δY⟩`. -/
theorem PrincipalConnection.eq_trivGammaTP_iff
    [FiniteDimensional ℝ EB] [FiniteDimensional ℝ EG]
    (conn : PrincipalConnection IB IG G P)
    (p : ManifoldTotalSpace G P)
    (φ : CotangentBundle (IB.prod 𝓘(ℝ, EB →L[ℝ] ℝ)) (CotangentBundle IB B))
    (hφ : φ.1.1 = principalProj G P p)
    (ψ : CotangentBundle IB.tangent (TangentBundle IB B))
    (hψ : ψ.1.1 = principalProj G P p)
    (B' A C D : StrongDual ℝ (GroupLieAlgebra IG G))
    (X Y : GroupLieAlgebra IG G) :
    (⟨p, ψ, hψ, Y, C, D⟩ : TrivCotangentTangent IB IG G P) =
      conn.trivGammaTP ⟨p, φ, hφ, B', A, X⟩ ↔
    ∀ (fv : TangentSpace (IB.prod 𝓘(ℝ, EB →L[ℝ] ℝ)) φ.1)
      (uv : TangentSpace IB.tangent ψ.1),
      tangentPiM IB ⟨φ.1, fv⟩ = tangentTauM IB ⟨ψ.1, uv⟩ →
      ∀ (Z δY : GroupLieAlgebra IG G) (δB : StrongDual ℝ (GroupLieAlgebra IG G)),
        (φ.2 fv + A Z + δB X) + (ψ.2 uv + C Z + D δY) =
          tangentCotangentPairing IB ⟨φ.1, fv⟩ ⟨ψ.1, uv⟩ + δB Y + B' δY := by
  constructor
  · intro h fv uv hbase Z δY δB
    have hψ_eq : ψ = dufourGamma IB φ := congrArg TrivCotangentTangent.cotang h
    have hY : Y = X := congrArg TrivCotangentTangent.alg h
    have hC : C = -A := congrArg TrivCotangentTangent.coad₁ h
    have hD : D = B' := congrArg TrivCotangentTangent.coad₂ h
    have hduf := ((eq_dufourGamma_iff IB ψ φ).1 hψ_eq).2 fv uv hbase
    subst Y; subst C; subst D
    simp only [neg_apply]; linarith
  · intro hpair
    have hduf : ψ = dufourGamma IB φ := by
      rw [eq_dufourGamma_iff]
      refine ⟨hφ.trans hψ.symm, fun fv uv hbase ↦ ?_⟩
      have h0 := hpair fv uv hbase 0 0 0
      simpa only [map_zero, zero_apply, add_zero] using h0
    have hbase0 : tangentPiM IB ⟨φ.1, 0⟩ = tangentTauM IB ⟨ψ.1, 0⟩ := by
      rw [tangentPiM_apply, tangentTauM_apply]
      have hgen : ∀ (b₁ b₂ : B) (hb : b₁ = b₂),
          (⟨b₁, (tangentSpaceCastModel IB b₁).symm 0⟩ : TangentBundle IB B) =
            ⟨b₂, (tangentSpaceCastModel IB b₂).symm 0⟩ := by
        rintro b₁ _ rfl; rfl
      exact hgen φ.1.1 ψ.1.1 (hφ.trans hψ.symm)
    have hpair0 := fun Z δY δB ↦ hpair 0 0 hbase0 Z δY δB
    have hp00 : tangentCotangentPairing IB ⟨φ.1, 0⟩ ⟨ψ.1, 0⟩ = 0 := by
      rw [tangentCotangentPairing_apply]; simp
    have hD : D = B' := by
      ext δY
      have h0 := hpair0 0 δY 0
      simp only [map_zero, zero_apply, hp00, zero_add, add_zero] at h0
      exact h0
    have hC : C = -A := by
      ext Z
      have h0 := hpair0 Z 0 0
      simp only [map_zero, zero_apply, hp00, zero_add, add_zero] at h0
      rw [neg_apply]
      linarith
    have hY : Y = X := by
      apply conn.strongDualBidualEquiv.symm.injective
      ext δB
      rw [conn.strongDualBidualEquiv_symm_apply, conn.strongDualBidualEquiv_symm_apply]
      have h0 := hpair0 0 0 δB
      simp only [map_zero, hp00, zero_add, add_zero] at h0
      exact h0.symm
    exact TrivCotangentTangent.ext rfl hduf hY hC hD

/-- **Conjugacy of `γ_{TP}` and `γ̃_{TP}` (`\eqref{eq:triv_canonical_iso}`, `main.tex` L606–639)**:
`i_{T^*TP}(γ_{TP}(Θ)) = γ̃_{TP}(i_{T^*T^*P}(Θ))`. -/
theorem PrincipalConnection.trivTStarTP_dufourGamma_eq_trivGammaTP
    [FiniteDimensional ℝ EB] [FiniteDimensional ℝ EG] [IB.Boundaryless] [IG.Boundaryless]
    (conn : PrincipalConnection IB IG G P)
    (Θ : CotangentBundle ((IB.prod IG).prod 𝓘(ℝ, (EB × EG) →L[ℝ] ℝ))
      (CotangentBundle (IB.prod IG) (ManifoldTotalSpace G P))) :
    conn.trivTStarTP (dufourGamma (IB.prod IG) Θ) =
      conn.trivGammaTP (conn.trivTStarTStarP Θ) := by
  have : FiniteDimensional ℝ (EB × EG) := inferInstance
  set q := conn.trivTStarTStarP Θ
  have hΘ_eq : Θ = conn.trivTStarTStarP.symm q := (conn.trivTStarTStarP.symm_apply_apply Θ).symm
  rcases q with ⟨p, ⟨⟨b, φ0⟩, f_cov⟩, hbase, B', A, X⟩
  dsimp only at hbase; subst b
  let b₀ := principalProj G P p
  let φ : CotangentBundle (IB.prod 𝓘(ℝ, EB →L[ℝ] ℝ)) (CotangentBundle IB B) := ⟨⟨b₀, φ0⟩, f_cov⟩
  set lhs := conn.trivTStarTP (dufourGamma (IB.prod IG) Θ)
  have hlhs_symm : conn.trivTStarTP.symm lhs = dufourGamma (IB.prod IG) Θ :=
    conn.trivTStarTP.symm_apply_apply _
  have hduf_eq := (eq_dufourGamma_iff (IB.prod IG) (dufourGamma (IB.prod IG) Θ) Θ).1 rfl
  have hlhs_pt : lhs.point = p := by
    dsimp only [lhs]; rw [trivTStarTP_point, ← hduf_eq.1, hΘ_eq, trivTStarTStarP_symm_proj]; rfl
  rcases lhs with ⟨pL, ψL, hbL, YL, CL, DL⟩
  dsimp only at hlhs_pt; subst pL
  rw [conn.eq_trivGammaTP_iff p φ rfl ψL hbL B' A CL DL X YL]
  intro fv uv hbase_tan Z δY δB
  rcases ψL with ⟨⟨bL, vL⟩, ρL⟩
  dsimp only at hbL; subst bL
  let f_P := conn.trivTTStarP.symm ⟨p, ⟨⟨b₀, φ0⟩, fv⟩, rfl, B', Z, δB⟩
  let u_P := conn.trivTTP.symm ⟨p, ⟨⟨b₀, vL⟩, uv⟩, rfl, YL, Z, δY⟩
  have hf_proj : f_P.1 = Θ.1 := by
    dsimp only [f_P]; rw [trivTTStarP_symm_proj, hΘ_eq, trivTStarTStarP_symm_proj]
  have hu_proj : u_P.1 = (dufourGamma (IB.prod IG) Θ).1 := by
    dsimp only [u_P]; rw [trivTTP_symm_proj, ← hlhs_symm, trivTStarTP_symm_proj]
  have hf_mk : (⟨Θ.1, hf_proj ▸ f_P.2⟩ :
      TangentBundle ((IB.prod IG).prod 𝓘(ℝ, (EB × EG) →L[ℝ] ℝ))
        (CotangentBundle (IB.prod IG) (ManifoldTotalSpace G P))) = f_P := by
    have hgen : ∀ (x : TangentBundle ((IB.prod IG).prod 𝓘(ℝ, (EB × EG) →L[ℝ] ℝ))
        (CotangentBundle (IB.prod IG) (ManifoldTotalSpace G P)))
        (z : CotangentBundle (IB.prod IG) (ManifoldTotalSpace G P)) (hz : x.1 = z),
        (⟨z, hz ▸ x.2⟩ : TangentBundle ((IB.prod IG).prod 𝓘(ℝ, (EB × EG) →L[ℝ] ℝ)) _) = x := by
      rintro ⟨_, _⟩ _ rfl; rfl
    exact hgen f_P Θ.1 hf_proj
  have hu_mk : (⟨(dufourGamma (IB.prod IG) Θ).1, hu_proj ▸ u_P.2⟩ :
      TangentBundle (IB.prod IG).tangent
        (TangentBundle (IB.prod IG) (ManifoldTotalSpace G P))) = u_P := by
    have hgen : ∀ (x : TangentBundle (IB.prod IG).tangent
        (TangentBundle (IB.prod IG) (ManifoldTotalSpace G P)))
        (z : TangentBundle (IB.prod IG) (ManifoldTotalSpace G P)) (hz : x.1 = z),
        (⟨z, hz ▸ x.2⟩ : TangentBundle (IB.prod IG).tangent _) = x := by
      rintro ⟨_, _⟩ _ rfl; rfl
    exact hgen u_P (dufourGamma (IB.prod IG) Θ).1 hu_proj
  have hcompat_P : tangentPiM (IB.prod IG) ⟨Θ.1, hf_proj ▸ f_P.2⟩ =
      tangentTauM (IB.prod IG) ⟨(dufourGamma (IB.prod IG) Θ).1, hu_proj ▸ u_P.2⟩ := by
    rw [hf_mk, hu_mk]
    apply conn.trivTP.injective
    have h1 := conn.trivTP_tangentPiM_eq ⟨p, ⟨⟨b₀, φ0⟩, fv⟩, rfl, B', Z, δB⟩
    have h2 := conn.trivTP_tangentTauM_eq ⟨p, ⟨⟨b₀, vL⟩, uv⟩, rfl, YL, Z, δY⟩
    change conn.trivTP (tangentMap _ _ Bundle.TotalSpace.proj f_P) =
      conn.trivTP (tangentTauM (IB.prod IG) u_P)
    rw [h1, h2]
    refine TrivTangent.ext rfl ?_ rfl
    exact congrArg TotalSpace.snd hbase_tan
  have hP := hduf_eq.2 (hf_proj ▸ f_P.2) (hu_proj ▸ u_P.2) hcompat_P
  rw [hf_mk, hu_mk] at hP
  have hΘ_pair : Θ.2 (hf_proj ▸ f_P.2) = f_cov fv + A Z + δB X := by
    have hp1 := conn.trivTStarTStarP_pairing p φ0 f_cov fv B' A δB X Z
    have hgen : ∀ (z₁ z₂ : CotangentBundle (IB.prod IG) (ManifoldTotalSpace G P)) (h : z₁ = z₂)
        (g : TangentSpace ((IB.prod IG).prod 𝓘(ℝ, (EB × EG) →L[ℝ] ℝ)) z₂ →L[ℝ] ℝ)
        (u : TangentSpace ((IB.prod IG).prod 𝓘(ℝ, (EB × EG) →L[ℝ] ℝ)) z₁),
        g (h ▸ u) = g u := by rintro z₁ _ rfl g u; rfl
    rw [hgen _ _ hf_proj Θ.2 f_P.2]
    change (conn.trivTStarTStarP.symm ⟨p, ⟨⟨b₀, φ0⟩, f_cov⟩, rfl, B', A, X⟩).2 f_P.2 = _ at hp1
    rwa [← hΘ_eq] at hp1
  have hΨ_pair : (dufourGamma (IB.prod IG) Θ).2 (hu_proj ▸ u_P.2) = ρL uv + CL Z + DL δY := by
    have hp2 := conn.trivTStarTP_pairing p vL ρL uv YL Z δY CL DL
    have hgen : ∀ (z₁ z₂ : TangentBundle (IB.prod IG) (ManifoldTotalSpace G P)) (h : z₁ = z₂)
        (g : TangentSpace (IB.prod IG).tangent z₂ →L[ℝ] ℝ)
        (u : TangentSpace (IB.prod IG).tangent z₁),
        g (h ▸ u) = g u := by rintro z₁ _ rfl g u; rfl
    rw [hgen _ _ hu_proj (dufourGamma (IB.prod IG) Θ).2 u_P.2]
    change (conn.trivTStarTP.symm ⟨p, ⟨⟨b₀, vL⟩, ρL⟩, rfl, YL, CL, DL⟩).2 u_P.2 = _ at hp2
    rwa [hlhs_symm] at hp2
  have hRHS_pair := conn.tangentCotangentPairing_trivTTStarP_symm p ⟨⟨b₀, φ0⟩, fv⟩ ⟨⟨b₀, vL⟩, uv⟩
    rfl rfl hbase_tan B' δB YL Z δY
  rw [hΘ_pair, hΨ_pair, hRHS_pair] at hP
  linarith

/-! ### Section 4.11: Trivialized symplectic-based isomorphism `β̃_P` -/

/-- Trivialized symplectic-based isomorphism `β̃_P` (`\eqref{eq:triv_beta}`, `main.tex` L651–652):
`(p, φ, A, Y, B) ↦ (p, β_B(φ) ˙- Ω^*_φ(A), A, ad^*_Y(A) - B, Y)`. -/
@[expose] def PrincipalConnection.trivBetaP [FiniteDimensional ℝ EG]
    (conn : PrincipalConnection IB IG G P)
    (q : TrivTangentCotangent IB IG G P) : TrivDoubleCotangent IB IG G P :=
  let hu : (tangentPiM IB q.ttcot).1 = principalProj G P q.point :=
    (tangentPiM_proj IB q.ttcot).trans q.base_eq
  let u : TangentSpace IB (principalProj G P q.point) := hu ▸ (tangentPiM IB q.ttcot).2
  let hβ : (tulczyjewBeta IB q.ttcot).1.1 = principalProj G P q.point :=
    (congrArg TotalSpace.proj (tulczyjewBeta_proj IB q.ttcot)).trans q.base_eq
  let η : TangentSpace IB (tulczyjewBeta IB q.ttcot).1.1 →L[ℝ] ℝ :=
    hβ.symm ▸ conn.curvatureCoreCovec q.point u q.coad
  { point := q.point
    cotcot := cotangentCotangentCoreSub IB (tulczyjewBeta IB q.ttcot) η
    base_eq := (congrArg TotalSpace.proj
      (cotangentCotangentCoreSub_proj IB (tulczyjewBeta IB q.ttcot) η)).trans hβ
    coad₁ := q.coad
    coad₂ := adDual (IG := IG) q.alg q.coad - q.coadDot
    alg := q.alg }

@[simp] theorem PrincipalConnection.trivBetaP_point [FiniteDimensional ℝ EG]
    (conn : PrincipalConnection IB IG G P) (q : TrivTangentCotangent IB IG G P) :
    (conn.trivBetaP q).point = q.point := by rfl

@[simp] theorem PrincipalConnection.trivBetaP_cotcot [FiniteDimensional ℝ EG]
    (conn : PrincipalConnection IB IG G P) (q : TrivTangentCotangent IB IG G P) :
    (conn.trivBetaP q).cotcot =
      cotangentCotangentCoreSub IB (tulczyjewBeta IB q.ttcot)
        (((congrArg TotalSpace.proj (tulczyjewBeta_proj IB q.ttcot)).trans q.base_eq).symm ▸
          conn.curvatureCoreCovec q.point
            (((tangentPiM_proj IB q.ttcot).trans q.base_eq) ▸ (tangentPiM IB q.ttcot).2)
            q.coad) := by rfl

@[simp] theorem PrincipalConnection.trivBetaP_coad₁ [FiniteDimensional ℝ EG]
    (conn : PrincipalConnection IB IG G P) (q : TrivTangentCotangent IB IG G P) :
    (conn.trivBetaP q).coad₁ = q.coad := by rfl

@[simp] theorem PrincipalConnection.trivBetaP_coad₂ [FiniteDimensional ℝ EG]
    (conn : PrincipalConnection IB IG G P) (q : TrivTangentCotangent IB IG G P) :
    (conn.trivBetaP q).coad₂ = adDual (IG := IG) q.alg q.coad - q.coadDot := by rfl

@[simp] theorem PrincipalConnection.trivBetaP_alg [FiniteDimensional ℝ EG]
    (conn : PrincipalConnection IB IG G P) (q : TrivTangentCotangent IB IG G P) :
    (conn.trivBetaP q).alg = q.alg := by rfl

/-- Inverse of the trivialized symplectic-based isomorphism `β̃_P⁻¹`:
`(p, Θ, A, C₁, Y) ↦ (p, β_B⁻¹(Θ) ˙- Ω^*_{(p, Θ)}(A), A, Y, -C₁ + ad^*_Y(A))`. -/
@[expose] def PrincipalConnection.trivBetaPInv [FiniteDimensional ℝ EB] [FiniteDimensional ℝ EG]
    (conn : PrincipalConnection IB IG G P)
    (r : TrivDoubleCotangent IB IG G P) : TrivTangentCotangent IB IG G P :=
  let hu : (xiTM IB r.cotcot).1 = principalProj G P r.point :=
    (xiTM_proj IB r.cotcot).trans r.base_eq
  let u : TangentSpace IB (principalProj G P r.point) := hu ▸ (xiTM IB r.cotcot).2
  let hβ : (tulczyjewBetaInv IB r.cotcot).1.1 = principalProj G P r.point :=
    (congrArg TotalSpace.proj (tulczyjewBetaInv_proj IB r.cotcot)).trans r.base_eq
  let η : TangentSpace IB (tulczyjewBetaInv IB r.cotcot).1.1 →L[ℝ] ℝ :=
    hβ.symm ▸ conn.curvatureCoreCovec r.point u r.coad₁
  { point := r.point
    ttcot := tangentCotangentCoreSub IB (tulczyjewBetaInv IB r.cotcot) η
    base_eq := (congrArg TotalSpace.proj
      (tangentCotangentCoreSub_proj IB (tulczyjewBetaInv IB r.cotcot) η)).trans hβ
    coad := r.coad₁
    alg := r.alg
    coadDot := -r.coad₂ + adDual (IG := IG) r.alg r.coad₁ }

/-- Derivation identity `β̃_P = γ̃_{TP}⁻¹ ∘ α̃_P` (`main.tex` L644–652). -/
theorem PrincipalConnection.trivBetaP_eq_trivGammaTPInv_comp_trivAlphaP
    [FiniteDimensional ℝ EG] (conn : PrincipalConnection IB IG G P)
    (q : TrivTangentCotangent IB IG G P) :
    conn.trivBetaP q = conn.trivGammaTPInv (conn.trivAlphaP q) := by
  rcases q with ⟨p, ⟨⟨b, φ0⟩, φv⟩, hbase, A, Y, Bdot⟩
  dsimp only at hbase; subst b
  let φ : TangentBundle (IB.prod 𝓘(ℝ, EB →L[ℝ] ℝ)) (CotangentBundle IB B) :=
    ⟨⟨principalProj G P p, φ0⟩, φv⟩
  let hu_φ : (tangentPiM IB φ).1 = principalProj G P p := (tangentPiM_proj IB φ).trans rfl
  let η₀ : TangentSpace IB (principalProj G P p) →L[ℝ] ℝ :=
    conn.curvatureCoreCovec p (hu_φ ▸ (tangentPiM IB φ).2) A
  let hα_φ : (tulczyjewAlpha IB φ).1.1 = principalProj G P p :=
    (congrArg TotalSpace.proj (tulczyjewAlpha_proj IB φ)).trans hu_φ
  let hβ_φ : (tulczyjewBeta IB φ).1.1 = principalProj G P p :=
    (congrArg TotalSpace.proj (tulczyjewBeta_proj IB φ)).trans rfl
  refine TrivDoubleCotangent.ext rfl ?_ rfl ?_ rfl
  · have h1 := dufourGammaInv_coreAdd IB (tulczyjewAlpha IB φ) (hα_φ.symm ▸ η₀)
    have h2 : cotangentCotangentCoreSub IB (dufourGammaInv IB (tulczyjewAlpha IB φ))
        (hα_φ.symm ▸ η₀) =
        cotangentCotangentCoreSub IB (tulczyjewBeta IB φ) (hβ_φ.symm ▸ η₀) := by
      have hgen : ∀ (z₁ z₂ : CotangentBundle (IB.prod 𝓘(ℝ, EB →L[ℝ] ℝ)) (CotangentBundle IB B))
          (hz : z₁ = z₂) (e₁ : z₁.1.1 = principalProj G P p) (e₂ : z₂.1.1 = principalProj G P p),
          cotangentCotangentCoreSub IB z₁ (e₁.symm ▸ η₀) =
            cotangentCotangentCoreSub IB z₂ (e₂.symm ▸ η₀) := by
        rintro z₁ _ rfl e₁ e₂; cases Subsingleton.elim e₁ e₂; rfl
      exact hgen _ _ (tulczyjewBeta_eq_dufourGammaInv_comp_alpha IB φ).symm hα_φ hβ_φ
    exact (h1.trans h2).symm
  · change (conn.trivBetaP _).coad₂ = -(conn.trivAlphaP _).coad₁
    rw [trivBetaP_coad₂, trivAlphaP_coad₁]; abel

@[simp] theorem PrincipalConnection.trivBetaP_left_inv
    [FiniteDimensional ℝ EB] [FiniteDimensional ℝ EG]
    (conn : PrincipalConnection IB IG G P) (q : TrivTangentCotangent IB IG G P) :
    conn.trivBetaPInv (conn.trivBetaP q) = q := by
  rcases q with ⟨p, ⟨⟨b, φ0⟩, φv⟩, hbase, A, Y, Bdot⟩
  dsimp only at hbase; subst b
  let φ : TangentBundle (IB.prod 𝓘(ℝ, EB →L[ℝ] ℝ)) (CotangentBundle IB B) :=
    ⟨⟨principalProj G P p, φ0⟩, φv⟩
  let q₀ : TrivTangentCotangent IB IG G P := ⟨p, φ, rfl, A, Y, Bdot⟩
  let r₀ := conn.trivBetaP q₀
  refine TrivTangentCotangent.ext rfl ?_ rfl rfl
    (by dsimp only [PrincipalConnection.trivBetaPInv, PrincipalConnection.trivBetaP]; abel)
  let hu_φ : (tangentPiM IB φ).1 = principalProj G P p := (tangentPiM_proj IB φ).trans rfl
  let hu_r : (xiTM IB r₀.cotcot).1 = principalProj G P p :=
    (xiTM_proj IB r₀.cotcot).trans r₀.base_eq
  have hu₁_eq : (hu_r ▸ (xiTM IB r₀.cotcot).2 : TangentSpace IB (principalProj G P p)) =
      (hu_φ ▸ (tangentPiM IB φ).2) := by
    have hgen : ∀ (z₁ z₂ : TangentBundle IB B) (hz : z₁ = z₂)
        (e₁ : z₁.1 = principalProj G P p) (e₂ : z₂.1 = principalProj G P p),
        (e₁ ▸ z₁.2 : TangentSpace IB (principalProj G P p)) = (e₂ ▸ z₂.2) := by
      rintro z₁ _ rfl e₁ e₂; cases Subsingleton.elim e₁ e₂; rfl
    exact hgen (xiTM IB r₀.cotcot) (tangentPiM IB φ)
      ((xiTM_cotangentCotangentCoreSub IB (tulczyjewBeta IB φ) _).trans (xiTM_tulczyjewBeta IB φ))
      hu_r hu_φ
  let η₀ : TangentSpace IB (principalProj G P p) →L[ℝ] ℝ :=
    conn.curvatureCoreCovec p (hu_φ ▸ (tangentPiM IB φ).2) A
  let hβ_φ : (tulczyjewBeta IB φ).1.1 = principalProj G P p :=
    (congrArg TotalSpace.proj (tulczyjewBeta_proj IB φ)).trans rfl
  have hr₀_cot : r₀.cotcot = cotangentCotangentCoreSub IB (tulczyjewBeta IB φ) (hβ_φ.symm ▸ η₀) :=
    rfl
  have hinv_cot : tulczyjewBetaInv IB r₀.cotcot =
      tangentCotangentCoreAdd IB φ ((rfl : φ.1.1 = principalProj G P p).symm ▸ η₀) := by
    rw [hr₀_cot]
    have h1 := tulczyjewBetaInv_coreSub IB (tulczyjewBeta IB φ) (hβ_φ.symm ▸ η₀)
    have h2 : tangentCotangentCoreAdd IB (tulczyjewBetaInv IB (tulczyjewBeta IB φ))
        (hβ_φ.symm ▸ η₀) =
        tangentCotangentCoreAdd IB φ ((rfl : φ.1.1 = principalProj G P p).symm ▸ η₀) := by
      have hgen : ∀ (t₁ t₂ : TangentBundle (IB.prod 𝓘(ℝ, EB →L[ℝ] ℝ)) (CotangentBundle IB B))
          (ht : t₁ = t₂) (e₁ : t₁.1.1 = principalProj G P p) (e₂ : t₂.1.1 = principalProj G P p),
          tangentCotangentCoreAdd IB t₁ (e₁.symm ▸ η₀) =
            tangentCotangentCoreAdd IB t₂ (e₂.symm ▸ η₀) := by
        rintro t₁ _ rfl e₁ e₂; cases Subsingleton.elim e₁ e₂; rfl
      exact hgen _ _ (tulczyjewBeta_left_inv IB φ) hβ_φ rfl
    exact h1.trans h2
  have hsub_eq : (conn.trivBetaPInv r₀).ttcot =
      tangentCotangentCoreSub IB
        (tangentCotangentCoreAdd IB φ ((rfl : φ.1.1 = principalProj G P p).symm ▸ η₀))
        ((rfl : φ.1.1 = principalProj G P p).symm ▸ η₀) := by
    let hβ_r : (tulczyjewBetaInv IB r₀.cotcot).1.1 = principalProj G P p :=
      (congrArg TotalSpace.proj (tulczyjewBetaInv_proj IB r₀.cotcot)).trans r₀.base_eq
    change tangentCotangentCoreSub IB (tulczyjewBetaInv IB r₀.cotcot)
        (hβ_r.symm ▸ conn.curvatureCoreCovec p (hu_r ▸ (xiTM IB r₀.cotcot).2) A) = _
    rw [hu₁_eq]
    have hgen : ∀ (t₁ t₂ : TangentBundle (IB.prod 𝓘(ℝ, EB →L[ℝ] ℝ)) (CotangentBundle IB B))
        (ht : t₁ = t₂) (e₁ : t₁.1.1 = principalProj G P p) (e₂ : t₂.1.1 = principalProj G P p),
        tangentCotangentCoreSub IB t₁ (e₁.symm ▸ η₀) =
          tangentCotangentCoreSub IB t₂ (e₂.symm ▸ η₀) := by
      rintro t₁ _ rfl e₁ e₂; cases Subsingleton.elim e₁ e₂; rfl
    exact hgen _ _ hinv_cot hβ_r rfl
  exact hsub_eq.trans (tangentCotangentCoreSub_add_cancel IB φ _)

@[simp] theorem PrincipalConnection.trivBetaP_right_inv
    [FiniteDimensional ℝ EB] [FiniteDimensional ℝ EG]
    (conn : PrincipalConnection IB IG G P) (r : TrivDoubleCotangent IB IG G P) :
    conn.trivBetaP (conn.trivBetaPInv r) = r := by
  rcases r with ⟨p, ⟨⟨b, φ0⟩, f_cov⟩, hbase, A, C₁, Y⟩
  dsimp only at hbase; subst b
  let Θ : CotangentBundle (IB.prod 𝓘(ℝ, EB →L[ℝ] ℝ)) (CotangentBundle IB B) :=
    ⟨⟨principalProj G P p, φ0⟩, f_cov⟩
  let r₀ : TrivDoubleCotangent IB IG G P := ⟨p, Θ, rfl, A, C₁, Y⟩
  let q₀ := conn.trivBetaPInv r₀
  refine TrivDoubleCotangent.ext rfl ?_ rfl
    (by dsimp only [PrincipalConnection.trivBetaP, PrincipalConnection.trivBetaPInv]; abel) rfl
  let hu_Θ : (xiTM IB Θ).1 = principalProj G P p := (xiTM_proj IB Θ).trans rfl
  let hu_q : (tangentPiM IB q₀.ttcot).1 = principalProj G P p :=
    (tangentPiM_proj IB q₀.ttcot).trans q₀.base_eq
  have hu₁_eq : (hu_q ▸ (tangentPiM IB q₀.ttcot).2 : TangentSpace IB (principalProj G P p)) =
      (hu_Θ ▸ (xiTM IB Θ).2) := by
    have hgen : ∀ (z₁ z₂ : TangentBundle IB B) (hz : z₁ = z₂)
        (e₁ : z₁.1 = principalProj G P p) (e₂ : z₂.1 = principalProj G P p),
        (e₁ ▸ z₁.2 : TangentSpace IB (principalProj G P p)) = (e₂ ▸ z₂.2) := by
      rintro z₁ _ rfl e₁ e₂; cases Subsingleton.elim e₁ e₂; rfl
    exact hgen (tangentPiM IB q₀.ttcot) (xiTM IB Θ)
      ((tangentPiM_tangentCotangentCoreSub IB (tulczyjewBetaInv IB Θ) _).trans
        (tangentPiM_tulczyjewBetaInv IB Θ)) hu_q hu_Θ
  let η₀ : TangentSpace IB (principalProj G P p) →L[ℝ] ℝ :=
    conn.curvatureCoreCovec p (hu_Θ ▸ (xiTM IB Θ).2) A
  let hβ_Θ : (tulczyjewBetaInv IB Θ).1.1 = principalProj G P p :=
    (congrArg TotalSpace.proj (tulczyjewBetaInv_proj IB Θ)).trans rfl
  have hq₀_ttc : q₀.ttcot = tangentCotangentCoreSub IB (tulczyjewBetaInv IB Θ) (hβ_Θ.symm ▸ η₀) :=
    rfl
  have hβ_ttc : tulczyjewBeta IB q₀.ttcot =
      cotangentCotangentCoreAdd IB Θ ((rfl : Θ.1.1 = principalProj G P p).symm ▸ η₀) := by
    rw [hq₀_ttc]
    have h1 := tulczyjewBeta_coreSub IB (tulczyjewBetaInv IB Θ) (hβ_Θ.symm ▸ η₀)
    have h2 : cotangentCotangentCoreAdd IB (tulczyjewBeta IB (tulczyjewBetaInv IB Θ))
        (hβ_Θ.symm ▸ η₀) =
        cotangentCotangentCoreAdd IB Θ ((rfl : Θ.1.1 = principalProj G P p).symm ▸ η₀) := by
      have hgen : ∀ (c₁ c₂ : CotangentBundle (IB.prod 𝓘(ℝ, EB →L[ℝ] ℝ)) (CotangentBundle IB B))
          (hc : c₁ = c₂) (e₁ : c₁.1.1 = principalProj G P p) (e₂ : c₂.1.1 = principalProj G P p),
          cotangentCotangentCoreAdd IB c₁ (e₁.symm ▸ η₀) =
            cotangentCotangentCoreAdd IB c₂ (e₂.symm ▸ η₀) := by
        rintro c₁ _ rfl e₁ e₂; cases Subsingleton.elim e₁ e₂; rfl
      exact hgen _ _ (tulczyjewBeta_right_inv IB Θ) hβ_Θ rfl
    exact h1.trans h2
  have hsub_eq : (conn.trivBetaP q₀).cotcot =
      cotangentCotangentCoreSub IB
        (cotangentCotangentCoreAdd IB Θ ((rfl : Θ.1.1 = principalProj G P p).symm ▸ η₀))
        ((rfl : Θ.1.1 = principalProj G P p).symm ▸ η₀) := by
    let hβ_q : (tulczyjewBeta IB q₀.ttcot).1.1 = principalProj G P p :=
      (congrArg TotalSpace.proj (tulczyjewBeta_proj IB q₀.ttcot)).trans rfl
    change cotangentCotangentCoreSub IB (tulczyjewBeta IB q₀.ttcot)
        (hβ_q.symm ▸ conn.curvatureCoreCovec p (hu_q ▸ (tangentPiM IB q₀.ttcot).2) A) = _
    rw [hu₁_eq]
    have hgen : ∀ (c₁ c₂ : CotangentBundle (IB.prod 𝓘(ℝ, EB →L[ℝ] ℝ)) (CotangentBundle IB B))
        (hc : c₁ = c₂) (e₁ : c₁.1.1 = principalProj G P p) (e₂ : c₂.1.1 = principalProj G P p),
        cotangentCotangentCoreSub IB c₁ (e₁.symm ▸ η₀) =
          cotangentCotangentCoreSub IB c₂ (e₂.symm ▸ η₀) := by
      rintro c₁ _ rfl e₁ e₂; cases Subsingleton.elim e₁ e₂; rfl
    exact hgen _ _ hβ_ttc hβ_q rfl
  exact hsub_eq.trans (cotangentCotangentCoreSub_add_cancel IB Θ _)

/-- `β̃_P` packaged as an equivalence `TrivTangentCotangent ≃ TrivDoubleCotangent`. -/
def PrincipalConnection.trivBetaPEquiv
    [FiniteDimensional ℝ EB] [FiniteDimensional ℝ EG]
    (conn : PrincipalConnection IB IG G P) :
    TrivTangentCotangent IB IG G P ≃ TrivDoubleCotangent IB IG G P where
  toFun := conn.trivBetaP
  invFun := conn.trivBetaPInv
  left_inv := conn.trivBetaP_left_inv
  right_inv := conn.trivBetaP_right_inv

/-- **Conjugacy of `β_P` and `β̃_P` (`\eqref{eq:triv_beta}`, `main.tex` L642–653)**:
`i_{T^*T^*P}(β_P(Φ)) = β̃_P(i_{TT^*P}(Φ))`. -/
theorem PrincipalConnection.trivTStarTStarP_tulczyjewBeta_eq_trivBetaP
    [FiniteDimensional ℝ EB] [FiniteDimensional ℝ EG] [IB.Boundaryless] [IG.Boundaryless]
    (conn : PrincipalConnection IB IG G P)
    (Φ : TangentBundle ((IB.prod IG).prod 𝓘(ℝ, (EB × EG) →L[ℝ] ℝ))
      (CotangentBundle (IB.prod IG) (ManifoldTotalSpace G P))) :
    conn.trivTStarTStarP (tulczyjewBeta (IB.prod IG) Φ) =
      conn.trivBetaP (conn.trivTTStarP Φ) := by
  have : CompleteSpace EB := FiniteDimensional.completeSpace ℝ EB
  have : FiniteDimensional ℝ (EB × EG) := inferInstance
  apply conn.trivGammaTPEquiv.injective
  change conn.trivGammaTP _ = conn.trivGammaTP _
  rw [← conn.trivTStarTP_dufourGamma_eq_trivGammaTP, tulczyjewBeta_eq_dufourGammaInv_comp_alpha,
    dufourGamma_right_inv, conn.trivTStarTP_tulczyjewAlpha_eq_trivAlphaP,
    conn.trivBetaP_eq_trivGammaTPInv_comp_trivAlphaP, conn.trivGammaTP_right_inv]

/-! ### Section 4.12: Diagram `\eqref{xy:triple_on_P}` and trivialized dynamics -/

/-- **Commutativity of the trivialized Tulczyjew triple on `P` (`\eqref{xy:triple_on_P}`,
`main.tex` L659–667)**. -/
theorem PrincipalConnection.trivPrincipalTriple_comm [FiniteDimensional ℝ EG]
    (conn : PrincipalConnection IB IG G P)
    (q : TrivTangentCotangent IB IG G P) :
    (conn.trivBetaP q).point = q.point ∧
    piTStarM IB (conn.trivBetaP q).cotcot = tauTStarM IB q.ttcot ∧
    (conn.trivBetaP q).coad₁ = q.coad ∧
    (conn.trivAlphaP q).point = q.point ∧
    piTM IB (conn.trivAlphaP q).cotang = tangentPiM IB q.ttcot ∧
    (conn.trivAlphaP q).alg = q.alg ∧
    conn.trivBetaP q = conn.trivGammaTPInv (conn.trivAlphaP q) :=
  ⟨rfl, by rw [trivBetaP_cotcot, piTStarM_cotangentCotangentCoreSub, piTStarM_tulczyjewBeta],
    rfl, rfl, by rw [trivAlphaP_cotang, piTM_cotangentTangentCoreAdd, piTM_tulczyjewAlpha],
    rfl, conn.trivBetaP_eq_trivGammaTPInv_comp_trivAlphaP q⟩

/-- Trivialized `∂_{TM} L̃_V ∈ T^*(TB)` component of `dL` at `V ∈ P ×_B TB × 𝔤`
(`main.tex` L672, L676). -/
@[expose] def PrincipalConnection.partialTML (conn : PrincipalConnection IB IG G P)
    (L : TangentBundle (IB.prod IG) (ManifoldTotalSpace G P) → ℝ)
    (V : TrivTangent IB IG G P) :
    CotangentBundle IB.tangent (TangentBundle IB B) :=
  (conn.trivTStarTP (lagrangianDifferential (IB.prod IG) L (conn.trivTP.symm V))).cotang

theorem PrincipalConnection.partialTML_base_eq (conn : PrincipalConnection IB IG G P)
    (L : TangentBundle (IB.prod IG) (ManifoldTotalSpace G P) → ℝ)
    (V : TrivTangent IB IG G P) :
    (conn.partialTML L V).1.1 = principalProj G P V.point := by
  dsimp only [partialTML]; rw [trivTStarTP_cotang_fst]; rfl

/-- Trivialized `∂_G L̃_V ∈ 𝔤^*` component of `dL` at `V ∈ P ×_B TB × 𝔤` (`main.tex` L672, L676). -/
@[expose] def PrincipalConnection.partialGL (conn : PrincipalConnection IB IG G P)
    (L : TangentBundle (IB.prod IG) (ManifoldTotalSpace G P) → ℝ)
    (V : TrivTangent IB IG G P) :
    StrongDual ℝ (GroupLieAlgebra IG G) :=
  (conn.trivTStarTP (lagrangianDifferential (IB.prod IG) L (conn.trivTP.symm V))).coad₁

/-- Trivialized `∂_𝔤 L̃_V ∈ 𝔤^*` component of `dL` at `V ∈ P ×_B TB × 𝔤` (`main.tex` L672, L676). -/
@[expose] def PrincipalConnection.partialAlgL (conn : PrincipalConnection IB IG G P)
    (L : TangentBundle (IB.prod IG) (ManifoldTotalSpace G P) → ℝ)
    (V : TrivTangent IB IG G P) :
    StrongDual ℝ (GroupLieAlgebra IG G) :=
  (conn.trivTStarTP (lagrangianDifferential (IB.prod IG) L (conn.trivTP.symm V))).coad₂

/-- Decomposition of `i_{T^*TP}(dL(i_{TP}⁻¹(V)))` (`\eqref{eq:dynamics}`, `main.tex` L672). -/
theorem PrincipalConnection.trivTStarTP_lagrangianDifferential
    (conn : PrincipalConnection IB IG G P)
    (L : TangentBundle (IB.prod IG) (ManifoldTotalSpace G P) → ℝ)
    (V : TrivTangent IB IG G P) :
    conn.trivTStarTP (lagrangianDifferential (IB.prod IG) L (conn.trivTP.symm V)) =
      { point := V.point
        cotang := conn.partialTML L V
        base_eq := conn.partialTML_base_eq L V
        alg := V.alg
        coad₁ := conn.partialGL L V
        coad₂ := conn.partialAlgL L V } := by
  refine TrivCotangentTangent.ext (by rw [trivTStarTP_point]; rfl) rfl ?_ rfl rfl
  rw [trivTStarTP_alg]
  exact conn.evalLinear_trivTP_symm V

/-- **Trivialized Lagrangian dynamics (`\eqref{eq:dynamics}`, `main.tex` L673–675)**:
`q ∈ i_{TT^*P}(𝒟)` iff `q = α̃_P⁻¹(p, ∂_{TB} L̃_V, X, ∂_G L̃_V, ∂_𝔤 L̃_V)` for some
`V = (p, v, X) ∈ P ×_B TB × 𝔤`. -/
theorem PrincipalConnection.mem_trivLagrangianDynamics_iff
    [CompleteSpace EB] [FiniteDimensional ℝ EG] [IB.Boundaryless] [IG.Boundaryless]
    (conn : PrincipalConnection IB IG G P)
    (L : TangentBundle (IB.prod IG) (ManifoldTotalSpace G P) → ℝ)
    (q : TrivTangentCotangent IB IG G P) :
    q ∈ conn.trivTTStarP '' lagrangianDynamics (IB.prod IG) L ↔
      ∃ V : TrivTangent IB IG G P,
        let hb := conn.partialTML_base_eq L V
        let hu : (piTM IB (conn.partialTML L V)).1 = principalProj G P V.point :=
          (congrArg TotalSpace.proj (piTM_apply IB (conn.partialTML L V))).trans hb
        let hα : (tulczyjewAlphaInv IB (conn.partialTML L V)).1.1 = principalProj G P V.point :=
          ((congrArg TotalSpace.proj (tulczyjewAlphaInv_proj IB (conn.partialTML L V))).trans
            (xiTStarM_proj IB (conn.partialTML L V))).trans hb
        q =
          { point := V.point
            ttcot := tangentCotangentCoreSub IB
              (tulczyjewAlphaInv IB (conn.partialTML L V))
              (hα.symm ▸ conn.curvatureCoreCovec V.point
                (hu ▸ (piTM IB (conn.partialTML L V)).2) (conn.partialAlgL L V))
            base_eq := (congrArg TotalSpace.proj (tangentCotangentCoreSub_proj IB
              (tulczyjewAlphaInv IB (conn.partialTML L V)) _)).trans hα
            coad := conn.partialAlgL L V
            alg := V.alg
            coadDot := conn.partialGL L V + adDual (IG := IG) V.alg (conn.partialAlgL L V) } := by
  constructor
  · rintro ⟨Φ, ⟨z, hz⟩, rfl⟩
    let V := conn.trivTP z
    refine ⟨V, ?_⟩
    have hz_symm : conn.trivTP.symm V = z := conn.trivTP.symm_apply_apply z
    have hα : conn.trivAlphaP (conn.trivTTStarP Φ) =
        conn.trivTStarTP (lagrangianDifferential (IB.prod IG) L (conn.trivTP.symm V)) := by
      rw [← conn.trivTStarTP_tulczyjewAlpha_eq_trivAlphaP, ← hz, hz_symm]
    have hinv := congrArg conn.trivAlphaPInv hα
    rw [conn.trivAlphaP_left_inv, conn.trivTStarTP_lagrangianDifferential] at hinv
    exact hinv
  · rintro ⟨V, rfl⟩
    refine ⟨conn.trivTTStarP.symm (conn.trivAlphaPInv
      (conn.trivTStarTP (lagrangianDifferential (IB.prod IG) L (conn.trivTP.symm V)))), ?_, ?_⟩
    · refine ⟨conn.trivTP.symm V, ?_⟩
      apply conn.trivTStarTP.injective
      rw [conn.trivTStarTP_tulczyjewAlpha_eq_trivAlphaP, conn.trivTTStarP.apply_symm_apply,
        conn.trivAlphaP_right_inv]
    · rw [conn.trivTTStarP.apply_symm_apply, conn.trivTStarTP_lagrangianDifferential]; rfl

/-- Trivialized `∂_{T^*M} H̃_𝔄 ∈ T^*(T^*B)` component of `dH` at `𝔄 ∈ P ×_B T^*B × 𝔤^*`
(`main.tex` L681). -/
@[expose] def PrincipalConnection.partialTStarMH [FiniteDimensional ℝ EG]
    (conn : PrincipalConnection IB IG G P)
    (H : CotangentBundle (IB.prod IG) (ManifoldTotalSpace G P) → ℝ)
    (𝔄 : TrivCotangent IB IG G P) :
    CotangentBundle (IB.prod 𝓘(ℝ, EB →L[ℝ] ℝ)) (CotangentBundle IB B) :=
  (conn.trivTStarTStarP (hamiltonianDifferential (IB.prod IG) H (conn.trivTStarP.symm 𝔄))).cotcot

theorem PrincipalConnection.partialTStarMH_base_eq [FiniteDimensional ℝ EG]
    (conn : PrincipalConnection IB IG G P)
    (H : CotangentBundle (IB.prod IG) (ManifoldTotalSpace G P) → ℝ)
    (𝔄 : TrivCotangent IB IG G P) :
    (conn.partialTStarMH H 𝔄).1.1 = principalProj G P 𝔄.point := by
  dsimp only [partialTStarMH]
  rw [trivTStarTStarP_cotcot_fst, cotangentHorProj_apply]
  dsimp only
  rw [hamiltonianDifferential_proj, trivTStarP_symm_proj]

/-- Trivialized `∂_G H̃_𝔄 ∈ 𝔤^*` component of `dH` at `𝔄 ∈ P ×_B T^*B × 𝔤^*` (`main.tex` L681). -/
@[expose] def PrincipalConnection.partialGH [FiniteDimensional ℝ EG]
    (conn : PrincipalConnection IB IG G P)
    (H : CotangentBundle (IB.prod IG) (ManifoldTotalSpace G P) → ℝ)
    (𝔄 : TrivCotangent IB IG G P) :
    StrongDual ℝ (GroupLieAlgebra IG G) :=
  (conn.trivTStarTStarP (hamiltonianDifferential (IB.prod IG) H (conn.trivTStarP.symm 𝔄))).coad₂

/-- Trivialized `∂_{𝔤^*} H̃_𝔄 ∈ 𝔤` component of `dH` at `𝔄 ∈ P ×_B T^*B × 𝔤^*` (`main.tex` L681).
-/
@[expose] def PrincipalConnection.partialCoadH [FiniteDimensional ℝ EG]
    (conn : PrincipalConnection IB IG G P)
    (H : CotangentBundle (IB.prod IG) (ManifoldTotalSpace G P) → ℝ)
    (𝔄 : TrivCotangent IB IG G P) :
    GroupLieAlgebra IG G :=
  (conn.trivTStarTStarP (hamiltonianDifferential (IB.prod IG) H (conn.trivTStarP.symm 𝔄))).alg

/-- Decomposition of `i_{T^*T^*P}(dH(i_{T^*P}⁻¹(𝔄)))` (`\eqref{eq:dynamics_ham}`, `main.tex` L681).
-/
theorem PrincipalConnection.trivTStarTStarP_hamiltonianDifferential [FiniteDimensional ℝ EG]
    (conn : PrincipalConnection IB IG G P)
    (H : CotangentBundle (IB.prod IG) (ManifoldTotalSpace G P) → ℝ)
    (𝔄 : TrivCotangent IB IG G P) :
    conn.trivTStarTStarP (hamiltonianDifferential (IB.prod IG) H (conn.trivTStarP.symm 𝔄)) =
      { point := 𝔄.point
        cotcot := conn.partialTStarMH H 𝔄
        base_eq := conn.partialTStarMH_base_eq H 𝔄
        coad₁ := 𝔄.coad
        coad₂ := conn.partialGH H 𝔄
        alg := conn.partialCoadH H 𝔄 } := by
  refine TrivDoubleCotangent.ext (by rw [trivTStarTStarP_point]; rfl) rfl ?_ rfl rfl
  rw [trivTStarTStarP_coad₁]
  exact conn.trivTStarP_symm_comp_rightFundamentalCLM 𝔄

/-- **Repaired trivialized Hamiltonian dynamics (`\eqref{eq:dynamics_ham}`, `main.tex` L682–684,
repaired per Erratum #2)**:
`q ∈ i_{TT^*P}(𝒟_H)` iff `q` has `B = -∂_G H̃_𝔄 + ad^*_{∂_{𝔤^*} H̃_𝔄}(A)` (not `+∂_G H̃_𝔄 + ...`)
for some `𝔄 = (p, α, A) ∈ P ×_B T^*B × 𝔤^*`. -/
theorem PrincipalConnection.mem_trivHamiltonianDynamics_iff
    [FiniteDimensional ℝ EB] [FiniteDimensional ℝ EG] [IB.Boundaryless] [IG.Boundaryless]
    (conn : PrincipalConnection IB IG G P)
    (H : CotangentBundle (IB.prod IG) (ManifoldTotalSpace G P) → ℝ)
    (q : TrivTangentCotangent IB IG G P) :
    q ∈ conn.trivTTStarP '' hamiltonianDynamics (IB.prod IG) H ↔
      ∃ 𝔄 : TrivCotangent IB IG G P,
        let hb := conn.partialTStarMH_base_eq H 𝔄
        let hu : (xiTM IB (conn.partialTStarMH H 𝔄)).1 = principalProj G P 𝔄.point :=
          (xiTM_proj IB (conn.partialTStarMH H 𝔄)).trans hb
        let hβ : (tulczyjewBetaInv IB (conn.partialTStarMH H 𝔄)).1.1 = principalProj G P 𝔄.point :=
          (congrArg TotalSpace.proj (tulczyjewBetaInv_proj IB (conn.partialTStarMH H 𝔄))).trans hb
        q =
          { point := 𝔄.point
            ttcot := tangentCotangentCoreSub IB
              (tulczyjewBetaInv IB (conn.partialTStarMH H 𝔄))
              (hβ.symm ▸ conn.curvatureCoreCovec 𝔄.point
                (hu ▸ (xiTM IB (conn.partialTStarMH H 𝔄)).2) 𝔄.coad)
            base_eq := (congrArg TotalSpace.proj (tangentCotangentCoreSub_proj IB
              (tulczyjewBetaInv IB (conn.partialTStarMH H 𝔄)) _)).trans hβ
            coad := 𝔄.coad
            alg := conn.partialCoadH H 𝔄
            coadDot :=
              -conn.partialGH H 𝔄 + adDual (IG := IG) (conn.partialCoadH H 𝔄) 𝔄.coad } := by
  constructor
  · rintro ⟨Φ, ⟨z, hz⟩, rfl⟩
    let 𝔄 := conn.trivTStarP z
    refine ⟨𝔄, ?_⟩
    have hz_symm : conn.trivTStarP.symm 𝔄 = z := conn.trivTStarP.symm_apply_apply z
    have hβ : conn.trivBetaP (conn.trivTTStarP Φ) =
        conn.trivTStarTStarP
          (hamiltonianDifferential (IB.prod IG) H (conn.trivTStarP.symm 𝔄)) := by
      rw [← conn.trivTStarTStarP_tulczyjewBeta_eq_trivBetaP, ← hz, hz_symm]
    have hinv := congrArg conn.trivBetaPInv hβ
    rw [conn.trivBetaP_left_inv, conn.trivTStarTStarP_hamiltonianDifferential] at hinv
    exact hinv
  · rintro ⟨𝔄, rfl⟩
    refine ⟨conn.trivTTStarP.symm (conn.trivBetaPInv
      (conn.trivTStarTStarP (hamiltonianDifferential (IB.prod IG) H (conn.trivTStarP.symm 𝔄)))),
      ?_, ?_⟩
    · refine ⟨conn.trivTStarP.symm 𝔄, ?_⟩
      apply conn.trivTStarTStarP.injective
      rw [conn.trivTStarTStarP_tulczyjewBeta_eq_trivBetaP, conn.trivTTStarP.apply_symm_apply,
        conn.trivBetaP_right_inv]
    · rw [conn.trivTTStarP.apply_symm_apply, conn.trivTStarTStarP_hamiltonianDifferential]; rfl

end BaseVars

end Papers.arxiv_2401_01700

end
