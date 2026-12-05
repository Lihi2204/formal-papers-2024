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

public import Papers.arxiv_2401_01700.CotangentBundleTrivializations
public import Papers.arxiv_2401_01700.TulczyjewDynamics
public import TauCeti.Topology.Algebra.Module.Alternating.Curry

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.Geometry.Manifold.VectorBundle.CurveInTotalSpace
import TauCeti.Geometry.Manifold.VectorBundle.Translate
import TauCeti.Geometry.Manifold.VectorField.Related

/-!
# Trivialized Canonical Flip and Tulczyjew Map on a Principal Bundle with Connection

Formalizes Sections 4.3 and 4.8 (`main.tex` lines 418–463 and 545–585) of Grabowska–Korzeb–Krawczyk,
*Tulczyjew triple on the Atiyah algebroid with connection* (`arXiv:2401.01700v1`), under standard
Lean axioms:

* Trivialized Lie bracket of special horizontal-plus-fundamental vector fields (`main.tex` L429–440,
  repaired per Erratum #1) and the trivialized canonical flip `trivKappaP` (`κ̃_P`,
  `\eqref{eq:triv_kapp}`), proved conjugate to `canonicalFlip (IB.prod IG)` under `i_{TTP}`.
* Intrinsic agreement of `tangentCotangentPairing (IB.prod IG)` with `\eqref{eq:triv_ev_TT*P}`,
  curvature core covector `curvatureCoreCovec` (`Ω^*`), and trivialized Tulczyjew isomorphism
  `trivAlphaP` (`α̃_P`, `\eqref{eq:triv_alpha}`), proved conjugate to `tulczyjewAlpha (IB.prod IG)`.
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

/-! ### Section 4.3: Special vector field bracket and trivialized canonical flip `κ̃_P` -/

/-- Repaired Lie bracket of two special vector fields `X⃗ = χ^H + σ(X)` and `Y⃗ = η^H + σ(Y)`
(`main.tex` L429–440, repaired per Erratum #1):
`[X⃗, Y⃗](p) = [χ, η](π(p))^H_p + σ(-Ω_p(χ(π(p)), η(π(p))) + ⁅X, Y⁆)_p`. -/
theorem PrincipalConnection.mlieBracket_horizontalPlusFundamental
    [CompleteSpace EB] [CompleteSpace EG]
    (conn : PrincipalConnection IB IG G P)
    {χ η : ∀ b : B, TangentSpace IB b}
    (hχ : ContMDiff IB IB.tangent ∞ (fun b ↦ (TotalSpace.mk' EB b (χ b) : TangentBundle IB B)))
    (hη : ContMDiff IB IB.tangent ∞ (fun b ↦ (TotalSpace.mk' EB b (η b) : TangentBundle IB B)))
    (X Y : GroupLieAlgebra IG G) (p : ManifoldTotalSpace G P) :
    let : LieGroup IG (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)
    let Xvec : ∀ q : ManifoldTotalSpace G P, TangentSpace (IB.prod IG) q :=
      conn.horizontalLiftField χ + rightFundamentalVectorField (IB.prod IG) X
    let Yvec : ∀ q : ManifoldTotalSpace G P, TangentSpace (IB.prod IG) q :=
      conn.horizontalLiftField η + rightFundamentalVectorField (IB.prod IG) Y
    VectorField.mlieBracket (IB.prod IG) Xvec Yvec p =
      conn.horizontalLift p (VectorField.mlieBracket IB χ η (principalProj G P p)) +
        rightFundamentalVectorField (IB.prod IG)
          (-conn.curvatureHor p (χ (principalProj G P p))
            (η (principalProj G P p)) + ⁅X, Y⁆) p := by
  intro _ Xvec Yvec
  have : IsManifold IB (minSmoothness ℝ 2) B := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold IG (minSmoothness ℝ 2) G := IsManifold.of_le (n := ∞) (by simp)
  have : ContMDiffFiberBundle (minSmoothness ℝ 2) G P IB IG :=
    ContMDiffFiberBundle.of_le (n := ∞) (by simp)
  have hmdHχ : MDifferentiableAt (IB.prod IG) (IB.prod IG).tangent
      (T% (conn.horizontalLiftField χ)) p :=
    (conn.contMDiff_horizontalLiftField hχ p).mdifferentiableAt (by simp)
  have hmdHη : MDifferentiableAt (IB.prod IG) (IB.prod IG).tangent
      (T% (conn.horizontalLiftField η)) p :=
    (conn.contMDiff_horizontalLiftField hη p).mdifferentiableAt (by simp)
  have hmdFX : MDifferentiableAt (IB.prod IG) (IB.prod IG).tangent
      (T% (rightFundamentalVectorField (IB.prod IG) X)) p :=
    (TauCeti.PrincipalBundle.contMDiff_rightFundamentalVectorField (IB := IB) (n := ∞) (m := 1)
      (by simp) X p).mdifferentiableAt one_ne_zero
  have hmdFY : MDifferentiableAt (IB.prod IG) (IB.prod IG).tangent
      (T% (rightFundamentalVectorField (IB.prod IG) Y)) p :=
    (TauCeti.PrincipalBundle.contMDiff_rightFundamentalVectorField (IB := IB) (n := ∞) (m := 1)
      (by simp) Y p).mdifferentiableAt one_ne_zero
  have h1 : VectorField.mlieBracket (IB.prod IG) Xvec Yvec p =
      VectorField.mlieBracket (IB.prod IG) Xvec (conn.horizontalLiftField η) p +
        VectorField.mlieBracket (IB.prod IG) Xvec
          (rightFundamentalVectorField (IB.prod IG) Y) p :=
    VectorField.mlieBracket_add_right hmdHη hmdFY
  have h2 : VectorField.mlieBracket (IB.prod IG) Xvec (conn.horizontalLiftField η) p =
      VectorField.mlieBracket (IB.prod IG) (conn.horizontalLiftField χ)
        (conn.horizontalLiftField η) p +
      VectorField.mlieBracket (IB.prod IG) (rightFundamentalVectorField (IB.prod IG) X)
        (conn.horizontalLiftField η) p :=
    VectorField.mlieBracket_add_left hmdHχ hmdFX
  have h3 : VectorField.mlieBracket (IB.prod IG) Xvec
      (rightFundamentalVectorField (IB.prod IG) Y) p =
      VectorField.mlieBracket (IB.prod IG) (conn.horizontalLiftField χ)
        (rightFundamentalVectorField (IB.prod IG) Y) p +
      VectorField.mlieBracket (IB.prod IG) (rightFundamentalVectorField (IB.prod IG) X)
        (rightFundamentalVectorField (IB.prod IG) Y) p :=
    VectorField.mlieBracket_add_left hmdHχ hmdFX
  have hHY : VectorField.mlieBracket (IB.prod IG) (conn.horizontalLiftField χ)
      (rightFundamentalVectorField (IB.prod IG) Y) p = 0 :=
    congrFun (conn.mlieBracket_horizontalLift_fundamental hχ Y) p
  have hXH : VectorField.mlieBracket (IB.prod IG) (rightFundamentalVectorField (IB.prod IG) X)
      (conn.horizontalLiftField η) p = 0 := by
    rw [VectorField.mlieBracket_swap_apply, conn.mlieBracket_horizontalLift_fundamental hη X]
    simp only [Pi.zero_apply, neg_zero]
  have hXY : VectorField.mlieBracket (IB.prod IG) (rightFundamentalVectorField (IB.prod IG) X)
      (rightFundamentalVectorField (IB.prod IG) Y) p =
      rightFundamentalVectorField (IB.prod IG) ⁅X, Y⁆ p :=
    congrFun (TauCeti.PrincipalBundle.mlieBracket_rightFundamentalVectorField X Y) p
  have hHH := eq_add_of_sub_eq (conn.mlieBracket_horizontalLiftField_sub hχ hη p)
  rw [h1, h2, h3, hHY, hXH, hXY, add_zero, zero_add, hHH, rightFundamentalVectorField_add,
    rightFundamentalVectorField_neg, Pi.add_apply, Pi.neg_apply]
  abel

/-- Trivialized form of `[X⃗, Y⃗](p)` under `i_{TP}` (`main.tex` L440, repaired per Erratum #1). -/
theorem PrincipalConnection.trivTP_mlieBracket_horizontalPlusFundamental
    [CompleteSpace EB] [CompleteSpace EG]
    (conn : PrincipalConnection IB IG G P)
    {χ η : ∀ b : B, TangentSpace IB b}
    (hχ : ContMDiff IB IB.tangent ∞ (fun b ↦ (TotalSpace.mk' EB b (χ b) : TangentBundle IB B)))
    (hη : ContMDiff IB IB.tangent ∞ (fun b ↦ (TotalSpace.mk' EB b (η b) : TangentBundle IB B)))
    (X Y : GroupLieAlgebra IG G) (p : ManifoldTotalSpace G P) :
    let : LieGroup IG (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)
    let Xvec : ∀ q : ManifoldTotalSpace G P, TangentSpace (IB.prod IG) q :=
      conn.horizontalLiftField χ + rightFundamentalVectorField (IB.prod IG) X
    let Yvec : ∀ q : ManifoldTotalSpace G P, TangentSpace (IB.prod IG) q :=
      conn.horizontalLiftField η + rightFundamentalVectorField (IB.prod IG) Y
    conn.trivTP ⟨p, VectorField.mlieBracket (IB.prod IG) Xvec Yvec p⟩ =
      ⟨p, VectorField.mlieBracket IB χ η (principalProj G P p),
        -conn.curvatureHor p (χ (principalProj G P p)) (η (principalProj G P p)) + ⁅X, Y⁆⟩ := by
  intro _ Xvec Yvec
  have hbr := conn.mlieBracket_horizontalPlusFundamental hχ hη X Y p
  refine TrivTangent.ext rfl ?_ ?_
  · change mfderiv (IB.prod IG) IB (principalProj G P) p
      (VectorField.mlieBracket (IB.prod IG) Xvec Yvec p) = _
    rw [hbr, map_add, conn.mfderiv_principalProj_horizontalLift,
      mfderiv_principalProj_rightFundamentalVectorField, add_zero]
  · change conn.evalLinear p (VectorField.mlieBracket (IB.prod IG) Xvec Yvec p) = _
    rw [hbr, map_add, conn.evalLinear_horizontalLift, conn.evalLinear_fundamental, zero_add]

/-- Trivialized canonical flip `κ̃_P` (`\eqref{eq:triv_kapp}`, `main.tex` L460–461):
`(p, V, Y, X, Z) ↦ (p, κ_B(V), X, Y, Z + Ω_p(τ_{TB}(V), Tτ_B(V)) + ⁅X, Y⁆)`. -/
@[expose] def PrincipalConnection.trivKappaP
    (conn : PrincipalConnection IB IG G P)
    (q : TrivDoubleTangent IB IG G P) : TrivDoubleTangent IB IG G P :=
  let h1 : (tauTM IB q.ttang).1 = principalProj G P q.point :=
    (congrArg TotalSpace.proj (tauTM_apply IB q.ttang)).trans q.base_eq
  let h2 : (tangentTauM IB q.ttang).1 = principalProj G P q.point :=
    (tangentTauM_proj IB q.ttang).trans q.base_eq
  { point := q.point
    ttang := canonicalFlip IB q.ttang
    base_eq := by rw [canonicalFlip_proj_proj]; exact q.base_eq
    alg₁ := q.alg₂
    alg₂ := q.alg₁
    alg₃ := q.alg₃ +
      conn.curvatureHor q.point (h1 ▸ (tauTM IB q.ttang).2) (h2 ▸ (tangentTauM IB q.ttang).2) +
      ⁅q.alg₂, q.alg₁⁆ }

@[simp] theorem PrincipalConnection.trivKappaP_point
    (conn : PrincipalConnection IB IG G P) (q : TrivDoubleTangent IB IG G P) :
    (conn.trivKappaP q).point = q.point := by rfl

@[simp] theorem PrincipalConnection.trivKappaP_ttang
    (conn : PrincipalConnection IB IG G P) (q : TrivDoubleTangent IB IG G P) :
    (conn.trivKappaP q).ttang = canonicalFlip IB q.ttang := by rfl

@[simp] theorem PrincipalConnection.trivKappaP_alg₁
    (conn : PrincipalConnection IB IG G P) (q : TrivDoubleTangent IB IG G P) :
    (conn.trivKappaP q).alg₁ = q.alg₂ := by rfl

@[simp] theorem PrincipalConnection.trivKappaP_alg₂
    (conn : PrincipalConnection IB IG G P) (q : TrivDoubleTangent IB IG G P) :
    (conn.trivKappaP q).alg₂ = q.alg₁ := by rfl

@[simp] theorem PrincipalConnection.trivKappaP_alg₃
    (conn : PrincipalConnection IB IG G P) (q : TrivDoubleTangent IB IG G P) :
    (conn.trivKappaP q).alg₃ =
      q.alg₃ +
        conn.curvatureHor q.point
          (((congrArg TotalSpace.proj (tauTM_apply IB q.ttang)).trans q.base_eq) ▸
            (tauTM IB q.ttang).2)
          (((tangentTauM_proj IB q.ttang).trans q.base_eq) ▸ (tangentTauM IB q.ttang).2) +
        ⁅q.alg₂, q.alg₁⁆ := by rfl

private theorem curvatureHor_swap (conn : PrincipalConnection IB IG G P)
    (p : ManifoldTotalSpace G P) (v w : TangentSpace IB (principalProj G P p)) :
    conn.curvatureHor p w v = -conn.curvatureHor p v w := by
  rw [PrincipalConnection.curvatureHor_apply, PrincipalConnection.curvatureHor_apply,
    conn.curvature_apply_pair, conn.curvature_apply_pair]
  exact TauCeti.mextDeriv_apply_swap conn.form.1 p _ _

/-- `κ̃_P` is an involution (`κ̃_P ∘ κ̃_P = id`). -/
@[simp] theorem PrincipalConnection.trivKappaP_involutive [CompleteSpace EG]
    (conn : PrincipalConnection IB IG G P) (q : TrivDoubleTangent IB IG G P) :
    conn.trivKappaP (conn.trivKappaP q) = q := by
  let : LieGroup IG (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)
  rcases q with ⟨p, ⟨⟨b, v₁⟩, wv⟩, hbase, Y, X, Z⟩
  dsimp only at hbase; subst b
  let V : TangentBundle IB.tangent (TangentBundle IB B) := ⟨⟨principalProj G P p, v₁⟩, wv⟩
  let q₀ : TrivDoubleTangent IB IG G P := ⟨p, V, rfl, Y, X, Z⟩
  let q₁ := conn.trivKappaP q₀
  refine TrivDoubleTangent.ext rfl (canonicalFlip_involutive IB V) rfl rfl ?_
  let eV₁ : (tauTM IB V).1 = principalProj G P p :=
    (congrArg TotalSpace.proj (tauTM_apply IB V)).trans rfl
  let eV₂ : (tangentTauM IB V).1 = principalProj G P p :=
    (tangentTauM_proj IB V).trans rfl
  let ef₁ : (tauTM IB q₁.ttang).1 = principalProj G P p :=
    (congrArg TotalSpace.proj (tauTM_apply IB q₁.ttang)).trans q₁.base_eq
  let ef₂ : (tangentTauM IB q₁.ttang).1 = principalProj G P p :=
    (tangentTauM_proj IB q₁.ttang).trans q₁.base_eq
  have hgen : ∀ (z₁ z₂ : TangentBundle IB B) (hz : z₁ = z₂) (e₁ : z₁.1 = principalProj G P p)
      (e₂ : z₂.1 = principalProj G P p), (e₁ ▸ z₁.2) = (e₂ ▸ z₂.2) := by
    rintro z₁ _ rfl e₁ e₂; cases Subsingleton.elim e₁ e₂; rfl
  have h1 := hgen (tauTM IB q₁.ttang) (tangentTauM IB V) (tauTM_canonicalFlip IB V) ef₁ eV₂
  have h2 := hgen (tangentTauM IB q₁.ttang) (tauTM IB V) (tangentTauM_canonicalFlip IB V) ef₂ eV₁
  have hcurv :
      conn.curvatureHor p (ef₁ ▸ (tauTM IB q₁.ttang).2) (ef₂ ▸ (tangentTauM IB q₁.ttang).2) =
      -conn.curvatureHor p (eV₁ ▸ (tauTM IB V).2) (eV₂ ▸ (tangentTauM IB V).2) := by
    rw [h1, h2, curvatureHor_swap]
  have ha₁ : (conn.trivKappaP q₁).alg₃ =
      q₁.alg₃ +
        conn.curvatureHor p (ef₁ ▸ (tauTM IB q₁.ttang).2) (ef₂ ▸ (tangentTauM IB q₁.ttang).2) +
        ⁅Y, X⁆ := conn.trivKappaP_alg₃ q₁
  have ha₀ : q₁.alg₃ =
      Z + conn.curvatureHor p (eV₁ ▸ (tauTM IB V).2) (eV₂ ▸ (tangentTauM IB V).2) + ⁅X, Y⁆ :=
    conn.trivKappaP_alg₃ q₀
  change (conn.trivKappaP q₁).alg₃ = Z
  rw [ha₁, ha₀, hcurv, ← lie_skew X Y]
  abel

/-- `κ̃_P` packaged as an involutive equivalence on `TrivDoubleTangent`. -/
def PrincipalConnection.trivKappaPEquiv [CompleteSpace EG]
    (conn : PrincipalConnection IB IG G P) :
    TrivDoubleTangent IB IG G P ≃ TrivDoubleTangent IB IG G P where
  toFun := conn.trivKappaP
  invFun := conn.trivKappaP
  left_inv := conn.trivKappaP_involutive
  right_inv := conn.trivKappaP_involutive

/-- **Conjugacy of `κ_P` and `κ̃_P` (`\eqref{eq:triv_kapp}`, `main.tex` L418–462)**:
`i_{TTP}(κ_P(w)) = κ̃_P(i_{TTP}(w))`, proved intrinsically from Proposition 4.1,
the special vector field bracket, and core linearity (`\eqref{eq:1}`). -/
theorem PrincipalConnection.trivTTP_canonicalFlip_eq_trivKappaP
    [CompleteSpace EB] [CompleteSpace EG]
    (conn : PrincipalConnection IB IG G P)
    (w : TangentBundle (IB.prod IG).tangent
      (TangentBundle (IB.prod IG) (ManifoldTotalSpace G P))) :
    conn.trivTTP (canonicalFlip (IB.prod IG) w) = conn.trivKappaP (conn.trivTTP w) := by
  let : LieGroup IG (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)
  set q := conn.trivTTP w
  have hw_eq : w = conn.trivTTP.symm q := (conn.trivTTP.symm_apply_apply w).symm
  rcases q with ⟨p, ⟨⟨b, v₁⟩, ⟨v₂_raw, a_raw⟩⟩, hbase, Y, X, Z⟩
  dsimp only at hbase; subst b
  let b₀ := principalProj G P p
  let V : TangentBundle IB.tangent (TangentBundle IB B) := ⟨⟨b₀, v₁⟩, ⟨v₂_raw, a_raw⟩⟩
  let u₂ : TangentSpace IB b₀ := (tangentTauM IB V).2
  -- Construct local smooth base vector fields χ, η extending u₂ and v₁ near b₀
  let χ : ∀ b : B, TangentSpace IB b :=
    fun b ↦ (trivializationAt EB (TangentSpace IB) b₀).symm b u₂
  let η : ∀ b : B, TangentSpace IB b :=
    fun b ↦ (trivializationAt EB (TangentSpace IB) b₀).symm b v₁
  have hsm (v₀ : TangentSpace IB b₀) : ContMDiffAt IB IB.tangent ∞
      (fun b ↦ (TotalSpace.mk' EB b
        ((trivializationAt EB (TangentSpace IB) b₀).symm b v₀) : TangentBundle IB B)) b₀ := by
    rw [Bundle.contMDiffAt_totalSpace_iff]
    refine ⟨contMDiffAt_id, (contMDiffAt_const (I := IB) (I' := 𝓘(ℝ, EB)) (M' := EB)
      (c := tangentSpaceCastModel IB b₀ v₀)).congr_of_eventuallyEq ?_⟩
    filter_upwards [(trivializationAt EB (TangentSpace IB) b₀).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt' b₀)] with b hb
    exact congrArg Prod.snd ((trivializationAt EB (TangentSpace IB) b₀).apply_mk_symm hb v₀)
  have hχ_b₀ : χ b₀ = u₂ := TangentBundle.trivializationAt_symm_apply_self (I := IB) b₀ u₂
  have hη_b₀ : η b₀ = v₁ := TangentBundle.trivializationAt_symm_apply_self (I := IB) b₀ v₁
  have hχ_md : MDifferentiableAt IB IB.tangent (fun b ↦ (⟨b, χ b⟩ : TangentBundle IB B)) b₀ :=
    (hsm u₂).mdifferentiableAt (by simp)
  have hη_md : MDifferentiableAt IB IB.tangent (fun b ↦ (⟨b, η b⟩ : TangentBundle IB B)) b₀ :=
    (hsm v₁).mdifferentiableAt (by simp)
  let Xvec : ∀ r : ManifoldTotalSpace G P, TangentSpace (IB.prod IG) r :=
    conn.horizontalLiftField χ + rightFundamentalVectorField (IB.prod IG) X
  let Yvec : ∀ r : ManifoldTotalSpace G P, TangentSpace (IB.prod IG) r :=
    conn.horizontalLiftField η + rightFundamentalVectorField (IB.prod IG) Y
  have hXsec_sm : ContMDiffAt (IB.prod IG) (IB.prod IG).tangent ∞
      (fun r ↦ (TotalSpace.mk' (EB × EG) r (Xvec r) :
        TangentBundle (IB.prod IG) (ManifoldTotalSpace G P))) p :=
    (conn.contMDiffAt_horizontalLiftField (hsm u₂)).add_sectionAlong
      (contMDiffAt_totalSpaceMk_rightFundamentalVectorField contMDiffAt_id contMDiffAt_const)
  have hYsec_sm : ContMDiffAt (IB.prod IG) (IB.prod IG).tangent ∞
      (fun r ↦ (TotalSpace.mk' (EB × EG) r (Yvec r) :
        TangentBundle (IB.prod IG) (ManifoldTotalSpace G P))) p :=
    (conn.contMDiffAt_horizontalLiftField (hsm v₁)).add_sectionAlong
      (contMDiffAt_totalSpaceMk_rightFundamentalVectorField contMDiffAt_id contMDiffAt_const)
  -- Compute [Xvec, Yvec] p locally at p
  have hbr_XY : VectorField.mlieBracket (IB.prod IG) Xvec Yvec p =
      conn.horizontalLift p (VectorField.mlieBracket IB χ η b₀) +
        rightFundamentalVectorField (IB.prod IG) (-conn.curvatureHor p u₂ v₁ + ⁅X, Y⁆) p := by
    have hmdHχ := (conn.contMDiffAt_horizontalLiftField (hsm u₂)).mdifferentiableAt (by simp)
    have hmdHη := (conn.contMDiffAt_horizontalLiftField (hsm v₁)).mdifferentiableAt (by simp)
    have hmdFX := (TauCeti.PrincipalBundle.contMDiff_rightFundamentalVectorField (IB := IB)
      (n := ∞) (m := 1) (by simp) X p).mdifferentiableAt one_ne_zero
    have hmdFY := (TauCeti.PrincipalBundle.contMDiff_rightFundamentalVectorField (IB := IB)
      (n := ∞) (m := 1) (by simp) Y p).mdifferentiableAt one_ne_zero
    have h1 : VectorField.mlieBracket (IB.prod IG) Xvec Yvec p =
        VectorField.mlieBracket (IB.prod IG) Xvec (conn.horizontalLiftField η) p +
          VectorField.mlieBracket (IB.prod IG) Xvec
            (rightFundamentalVectorField (IB.prod IG) Y) p :=
      VectorField.mlieBracket_add_right hmdHη hmdFY
    have h2 : VectorField.mlieBracket (IB.prod IG) Xvec (conn.horizontalLiftField η) p =
        VectorField.mlieBracket (IB.prod IG) (conn.horizontalLiftField χ)
          (conn.horizontalLiftField η) p +
        VectorField.mlieBracket (IB.prod IG) (rightFundamentalVectorField (IB.prod IG) X)
          (conn.horizontalLiftField η) p :=
      VectorField.mlieBracket_add_left hmdHχ hmdFX
    have h3 : VectorField.mlieBracket (IB.prod IG) Xvec
        (rightFundamentalVectorField (IB.prod IG) Y) p =
        VectorField.mlieBracket (IB.prod IG) (conn.horizontalLiftField χ)
          (rightFundamentalVectorField (IB.prod IG) Y) p +
        VectorField.mlieBracket (IB.prod IG) (rightFundamentalVectorField (IB.prod IG) X)
          (rightFundamentalVectorField (IB.prod IG) Y) p :=
      VectorField.mlieBracket_add_left hmdHχ hmdFX
    have hHY : VectorField.mlieBracket (IB.prod IG) (conn.horizontalLiftField χ)
        (rightFundamentalVectorField (IB.prod IG) Y) p = 0 :=
      mlieBracket_of_rightInvariant_rightFundamentalVectorField hmdHχ
        (fun g r ↦ by
          have hvq : (χ (principalProj G P (op g • r)) : EB) = (χ (principalProj G P r) : EB) := by
            rw [principalProj_op_smul]
          rw [PrincipalConnection.horizontalLiftField_apply,
            PrincipalConnection.horizontalLiftField_apply, conn.mfderiv_op_smul_horizontalLift]
          exact congrArg (conn.horizontalLift (op g • r)) hvq.symm) Y
    have hXH : VectorField.mlieBracket (IB.prod IG) (rightFundamentalVectorField (IB.prod IG) X)
        (conn.horizontalLiftField η) p = 0 := by
      rw [VectorField.mlieBracket_swap_apply]
      have hηX := mlieBracket_of_rightInvariant_rightFundamentalVectorField hmdHη
        (fun g r ↦ by
          have hvq : (η (principalProj G P (op g • r)) : EB) = (η (principalProj G P r) : EB) := by
            rw [principalProj_op_smul]
          rw [PrincipalConnection.horizontalLiftField_apply,
            PrincipalConnection.horizontalLiftField_apply, conn.mfderiv_op_smul_horizontalLift]
          exact congrArg (conn.horizontalLift (op g • r)) hvq.symm) X
      rw [hηX, neg_zero]
    have : IsManifold IB (minSmoothness ℝ 2) B := IsManifold.of_le (n := ∞) (by simp)
    have : IsManifold IG (minSmoothness ℝ 2) G := IsManifold.of_le (n := ∞) (by simp)
    have : ContMDiffFiberBundle (minSmoothness ℝ 2) G P IB IG :=
      ContMDiffFiberBundle.of_le (n := ∞) (by simp)
    have hXY : VectorField.mlieBracket (IB.prod IG) (rightFundamentalVectorField (IB.prod IG) X)
        (rightFundamentalVectorField (IB.prod IG) Y) p =
        rightFundamentalVectorField (IB.prod IG) ⁅X, Y⁆ p :=
      congrFun (TauCeti.PrincipalBundle.mlieBracket_rightFundamentalVectorField X Y) p
    have hHH : VectorField.mlieBracket (IB.prod IG) (conn.horizontalLiftField χ)
        (conn.horizontalLiftField η) p =
        conn.horizontalLift p (VectorField.mlieBracket IB χ η b₀) -
          rightFundamentalVectorField (IB.prod IG) (conn.curvatureHor p u₂ v₁) p := by
      set Zbr := VectorField.mlieBracket (IB.prod IG) (conn.horizontalLiftField χ)
        (conn.horizontalLiftField η) p
      have hprojZ : mfderiv (IB.prod IG) IB (principalProj G P) p Zbr =
          VectorField.mlieBracket IB χ η b₀ :=
        TauCeti.mfderiv_mlieBracket_of_eventually_related (contMDiff_principalProj IB IG G P ∞ p)
          (by simp) hmdHχ hmdHη hχ_md hη_md
          (Filter.Eventually.of_forall fun r ↦ by
            rw [PrincipalConnection.horizontalLiftField_apply,
              conn.mfderiv_principalProj_horizontalLift])
          (Filter.Eventually.of_forall fun r ↦ by
            rw [PrincipalConnection.horizontalLiftField_apply,
              conn.mfderiv_principalProj_horizontalLift])
      have hcurv : conn.curvatureHor p (χ b₀) (η b₀) = -conn.evalLinear p Zbr := by
        have h := conn.curvature_eq_neg_form_mlieBracket_horizontalProj
          ((conn.contMDiffAt_horizontalLiftField (hsm u₂)).of_le (by simp))
          ((conn.contMDiffAt_horizontalLiftField (hsm v₁)).of_le (by simp))
        have hEq (u : ∀ b : B, TangentSpace IB b) :
            (fun r ↦ conn.horizontalProj r (conn.horizontalLiftField u r)) =
              conn.horizontalLiftField u :=
          funext fun r ↦ by
            rw [PrincipalConnection.horizontalLiftField_apply, conn.horizontalProj_horizontalLift]
        rw [hEq χ, hEq η, PrincipalConnection.horizontalLiftField_apply,
          PrincipalConnection.horizontalLiftField_apply,
          ← PrincipalConnection.curvatureHor_apply] at h
        exact h
      rw [hχ_b₀, hη_b₀] at hcurv
      have heval_eq : conn.evalLinear p Zbr = -conn.curvatureHor p u₂ v₁ :=
        neg_eq_iff_eq_neg.mp hcurv.symm
      have hsplit := conn.eq_horizontalLift_add_fundamental p Zbr
      rw [hprojZ, heval_eq, rightFundamentalVectorField_neg, Pi.neg_apply] at hsplit
      exact hsplit.trans (sub_eq_add_neg _ _).symm
    rw [h1, h2, h3, hHY, hXH, hXY, add_zero, zero_add, hHH, rightFundamentalVectorField_add,
      rightFundamentalVectorField_neg, Pi.add_apply, Pi.neg_apply]; abel
  -- Compute trivTTP on T Yvec (Xvec p) and T Xvec (Yvec p)
  have htriv_vec (U : ∀ b : B, TangentSpace IB b)
      (hU_sm : ContMDiffAt IB IB.tangent ∞ (fun b ↦ (⟨b, U b⟩ : TangentBundle IB B)) b₀)
      (A : GroupLieAlgebra IG G) (v : TangentSpace IB b₀) (C : GroupLieAlgebra IG G) :
      let Usec : ManifoldTotalSpace G P → TangentBundle (IB.prod IG) (ManifoldTotalSpace G P) :=
        fun r ↦ ⟨r, conn.horizontalLiftField U r + rightFundamentalVectorField (IB.prod IG) A r⟩
      conn.trivTTP (tangentMap (IB.prod IG) (IB.prod IG).tangent Usec
        (conn.trivTP.symm ⟨p, v, C⟩)) =
        { point := p
          ttang := tangentMap IB IB.tangent (fun b ↦ (⟨b, U b⟩ : TangentBundle IB B)) ⟨b₀, v⟩
          base_eq := rfl
          alg₁ := A
          alg₂ := C
          alg₃ := 0 } := by
    intro Usec
    have hmdU : MDifferentiableAt (IB.prod IG) (IB.prod IG).tangent Usec p :=
      ((conn.contMDiffAt_horizontalLiftField hU_sm).add_sectionAlong
        (contMDiffAt_totalSpaceMk_rightFundamentalVectorField contMDiffAt_id
          contMDiffAt_const)).mdifferentiableAt (by simp)
    have hTproj : tangentMap (IB.prod IG) IB (principalProj G P) ∘ Usec =
        (fun b ↦ (⟨b, U b⟩ : TangentBundle IB B)) ∘ principalProj G P := by
      funext r; refine TotalSpace.ext rfl (heq_of_eq ?_)
      change mfderiv (IB.prod IG) IB (principalProj G P) r
        (conn.horizontalLiftField U r + rightFundamentalVectorField (IB.prod IG) A r) =
        U (principalProj G P r)
      rw [map_add, PrincipalConnection.horizontalLiftField_apply,
        conn.mfderiv_principalProj_horizontalLift,
        mfderiv_principalProj_rightFundamentalVectorField, add_zero]
    have htt : tangentMap (IB.prod IG).tangent IB.tangent
        (tangentMap (IB.prod IG) IB (principalProj G P))
        (tangentMap (IB.prod IG) (IB.prod IG).tangent Usec (conn.trivTP.symm ⟨p, v, C⟩)) =
        tangentMap IB IB.tangent (fun b ↦ (⟨b, U b⟩ : TangentBundle IB B)) ⟨b₀, v⟩ := by
      have hc1 := tangentMap_comp_at (I := IB.prod IG) (I' := (IB.prod IG).tangent)
        (I'' := IB.tangent) (conn.trivTP.symm ⟨p, v, C⟩)
        ((((contMDiff_principalProj IB IG G P ∞).contMDiff_tangentMap
          (n := ∞) (m := ∞) (by simp)) (Usec p)).mdifferentiableAt (by simp)) hmdU
      have hc2 := tangentMap_comp_at (I := IB.prod IG) (I' := IB) (I'' := IB.tangent)
        (conn.trivTP.symm ⟨p, v, C⟩) (hU_sm.mdifferentiableAt (by simp))
        ((contMDiff_principalProj IB IG G P ∞ p).mdifferentiableAt (by simp))
      rw [← hc1, hTproj, hc2]; congr 1
      refine TotalSpace.ext rfl (heq_of_eq ?_)
      exact conn.mfderiv_principalProj_trivTP_symm ⟨p, v, C⟩
    have halg1 : conn.evalLinear p (Usec p).2 = A := by
      change conn.evalLinear p
        (conn.horizontalLiftField U p + rightFundamentalVectorField (IB.prod IG) A p) = A
      rw [map_add, PrincipalConnection.horizontalLiftField_apply, conn.evalLinear_horizontalLift,
        conn.evalLinear_fundamental, zero_add]
    have halg2 : conn.evalLinear p
        (mfderiv (IB.prod IG).tangent (IB.prod IG) Bundle.TotalSpace.proj (Usec p)
          (mfderiv (IB.prod IG) (IB.prod IG).tangent Usec p (conn.trivTP.symm ⟨p, v, C⟩).2)) =
        C := by
      have hc := mfderiv_comp_apply p
        (Bundle.mdifferentiableAt_proj (IB := IB.prod IG) (F := EB × EG)
          (E := TangentSpace (IB.prod IG)) (p := Usec p)) hmdU (conn.trivTP.symm ⟨p, v, C⟩).2
      have hid : Bundle.TotalSpace.proj ∘ Usec = id := rfl
      change mfderiv (IB.prod IG) (IB.prod IG) (Bundle.TotalSpace.proj ∘ Usec) p _ = _ at hc
      rw [hid, mfderiv_id] at hc; rw [← hc]
      exact conn.evalLinear_trivTP_symm ⟨p, v, C⟩
    have halg3 : (mfderiv (IB.prod IG).tangent 𝓘(ℝ, EG) (M' := EG)
        (fun z : TangentBundle (IB.prod IG) (ManifoldTotalSpace G P) ↦
          (conn.evalLinear z.1 z.2 : EG)) (Usec p)
        (mfderiv (IB.prod IG) (IB.prod IG).tangent Usec p (conn.trivTP.symm ⟨p, v, C⟩).2) : EG) =
        (0 : EG) := by
      have hmd_snd : MDifferentiableAt (IB.prod IG).tangent 𝓘(ℝ, EG) (M' := EG)
          (fun z : TangentBundle (IB.prod IG) (ManifoldTotalSpace G P) ↦
            (conn.evalLinear z.1 z.2 : EG)) (Usec p) :=
        ((contMDiff_snd (I := ((IB.prod IG).prod 𝓘(ℝ, EB))) (J := 𝓘(ℝ, EG))).comp
          conn.trivTPDiffeomorph.contMDiff (Usec p)).mdifferentiableAt (by simp)
      have hc := mfderiv_comp_apply p hmd_snd hmdU (conn.trivTP.symm ⟨p, v, C⟩).2
      have hconst : (fun r : ManifoldTotalSpace G P ↦
          (conn.evalLinear (Usec r).1 (Usec r).2 : EG)) = fun _ ↦ (A : EG) := by
        funext r
        change (conn.evalLinear r
          (conn.horizontalLiftField U r + rightFundamentalVectorField (IB.prod IG) A r) : EG) = A
        rw [map_add, PrincipalConnection.horizontalLiftField_apply, conn.evalLinear_horizontalLift,
          conn.evalLinear_fundamental, zero_add]
      have hmf := congrArg (fun f : ManifoldTotalSpace G P → EG ↦
        (mfderiv (IB.prod IG) 𝓘(ℝ, EG) (M' := EG) f p (conn.trivTP.symm ⟨p, v, C⟩).2 : EG)) hconst
      rw [← hc]
      exact hmf.trans (by
        rw [mfderiv_const (I := IB.prod IG) (I' := 𝓘(ℝ, EG)) (M' := EG) (c := (A : EG))]; rfl)
    exact TrivDoubleTangent.ext (by rw [trivTTP_point]; rfl) (by rw [trivTTP_ttang]; exact htt)
      (by rw [trivTTP_alg₁]; exact halg1) (by rw [trivTTP_alg₂]; exact halg2)
      (by rw [trivTTP_alg₃]; exact halg3)
  let Xsec : ManifoldTotalSpace G P → TangentBundle (IB.prod IG) (ManifoldTotalSpace G P) :=
    fun r ↦ ⟨r, Xvec r⟩
  let Ysec : ManifoldTotalSpace G P → TangentBundle (IB.prod IG) (ManifoldTotalSpace G P) :=
    fun r ↦ ⟨r, Yvec r⟩
  have hXsec_p : Xsec p = conn.trivTP.symm ⟨p, u₂, X⟩ := by
    refine TotalSpace.ext rfl (heq_of_eq ?_)
    dsimp only [Xsec, Xvec, Pi.add_apply]
    rw [trivTP_symm_snd, PrincipalConnection.horizontalLiftField_apply, hχ_b₀]
  have hYsec_p : Ysec p = conn.trivTP.symm ⟨p, v₁, Y⟩ := by
    refine TotalSpace.ext rfl (heq_of_eq ?_)
    dsimp only [Ysec, Yvec, Pi.add_apply]
    rw [trivTP_symm_snd, PrincipalConnection.horizontalLiftField_apply, hη_b₀]
  set w₀ := tangentMap (IB.prod IG) (IB.prod IG).tangent Ysec (Xsec p)
  set w' := tangentMap (IB.prod IG) (IB.prod IG).tangent Xsec (Ysec p)
  set V₀ := tangentMap IB IB.tangent (fun b ↦ (⟨b, η b⟩ : TangentBundle IB B)) ⟨b₀, χ b₀⟩
  have hw₀_triv : conn.trivTTP w₀ = ⟨p, V₀, rfl, Y, X, 0⟩ := by
    dsimp only [w₀, V₀]
    rw [hXsec_p, hχ_b₀]
    exact htriv_vec η (hsm v₁) Y u₂ X
  have hw'_triv : conn.trivTTP w' =
      ⟨p, tangentMap IB IB.tangent (fun b ↦ (⟨b, χ b⟩ : TangentBundle IB B)) ⟨b₀, η b₀⟩,
        rfl, X, Y, 0⟩ := by
    dsimp only [w']
    rw [hYsec_p, hη_b₀]
    exact htriv_vec χ (hsm u₂) X v₁ Y
  -- Decompose V as coreAdd IB V₀ u_core
  have hV₀_fst : V₀.1 = ⟨b₀, v₁⟩ := TotalSpace.ext rfl (heq_of_eq hη_b₀)
  have hV₀_snd_fst : V₀.2.1 = v₂_raw := by
    have h1 := tangentMap_vectorField_apply η hη_md (χ b₀)
    have h2 := congrArg (fun z : TangentBundle IB.tangent (TangentBundle IB B) ↦ z.2.1) h1
    dsimp only [V₀]; rw [h2, hχ_b₀]
    exact tangentTauM_snd IB V
  let u_core : TangentSpace IB b₀ := (tangentSpaceCastModel IB b₀).symm (a_raw - V₀.2.2)
  have hV_eq : coreAdd IB V₀ u_core = V := by
    refine TotalSpace.ext hV₀_fst (heq_of_eq (Prod.ext hV₀_snd_fst ?_))
    change V₀.2.2 + tangentSpaceCastModel IB b₀ u_core = a_raw
    dsimp only [u_core]; rw [ContinuousLinearEquiv.apply_symm_apply, add_sub_cancel]
  -- Express w as coreAdd (IB.prod IG) w₀ c_P
  have hw₀_p : w₀.1.1 = p := rfl
  let u_core_w₀ : TangentSpace IB (principalProj G P w₀.1.1) :=
    (congrArg (principalProj G P) hw₀_p).symm ▸ u_core
  let c_P : TangentSpace (IB.prod IG) w₀.1.1 :=
    conn.horizontalLift w₀.1.1 u_core_w₀ + rightFundamentalVectorField (IB.prod IG) Z w₀.1.1
  have hw₀_pt : (conn.trivTTP w₀).point = p := congrArg TrivDoubleTangent.point hw₀_triv
  have hw₀_tt : (conn.trivTTP w₀).ttang = V₀ := congrArg TrivDoubleTangent.ttang hw₀_triv
  have hw₀_a1 : (conn.trivTTP w₀).alg₁ = Y := congrArg TrivDoubleTangent.alg₁ hw₀_triv
  have hw₀_a2 : (conn.trivTTP w₀).alg₂ = X := congrArg TrivDoubleTangent.alg₂ hw₀_triv
  have hw₀_a3 : (conn.trivTTP w₀).alg₃ = 0 := congrArg TrivDoubleTangent.alg₃ hw₀_triv
  have hw_core : w = coreAdd (IB.prod IG) w₀ c_P := by
    have hc := conn.trivTTP_coreAdd w₀ u_core_w₀ Z
    apply conn.trivTTP.injective
    rw [hw_eq, conn.trivTTP.apply_symm_apply]
    symm
    refine TrivDoubleTangent.ext (hc.1.trans hw₀_pt) ?_
      (hc.2.2.1.trans hw₀_a1) (hc.2.2.2.1.trans hw₀_a2)
      (hc.2.2.2.2.trans (by rw [hw₀_a3, zero_add]))
    refine hc.2.1.trans ?_
    have hcore_eq : coreAdd IB (conn.trivTTP w₀).ttang u_core_w₀ = coreAdd IB V₀ u_core := by
      have hgen : ∀ (z₁ z₂ : TangentBundle IB.tangent (TangentBundle IB B)) (hz : z₁ = z₂)
          (u₁ : TangentSpace IB z₁.1.1) (u₂' : TangentSpace IB z₂.1.1),
          (u₁ : EB) = (u₂' : EB) → coreAdd IB z₁ u₁ = coreAdd IB z₂ u₂' := by
        rintro z₁ _ rfl u₁ u₂' hu; exact congrArg (coreAdd IB z₁) hu
      exact hgen _ _ hw₀_tt u_core_w₀ u_core rfl
    exact hcore_eq.trans hV_eq
  -- Apply canonicalFlip (IB.prod IG) using core linearity + Proposition 4.1
  have hw'_p : w'.1.1 = p := rfl
  have hw'_pt : (conn.trivTTP w').point = p := congrArg TrivDoubleTangent.point hw'_triv
  have hw'_tt : (conn.trivTTP w').ttang =
      tangentMap IB IB.tangent (fun b ↦ (⟨b, χ b⟩ : TangentBundle IB B)) ⟨b₀, η b₀⟩ :=
    congrArg TrivDoubleTangent.ttang hw'_triv
  have hw'_a1 : (conn.trivTTP w').alg₁ = X := congrArg TrivDoubleTangent.alg₁ hw'_triv
  have hw'_a2 : (conn.trivTTP w').alg₂ = Y := congrArg TrivDoubleTangent.alg₂ hw'_triv
  have hw'_a3 : (conn.trivTTP w').alg₃ = 0 := congrArg TrivDoubleTangent.alg₃ hw'_triv
  let u_br_w' : TangentSpace IB (principalProj G P w'.1.1) :=
    (congrArg (principalProj G P) hw'_p).symm ▸ VectorField.mlieBracket IB χ η b₀
  let c_br : TangentSpace (IB.prod IG) w'.1.1 :=
    conn.horizontalLift w'.1.1 u_br_w' +
      rightFundamentalVectorField (IB.prod IG) (-conn.curvatureHor p u₂ v₁ + ⁅X, Y⁆) w'.1.1
  have hflip_w₀ : canonicalFlip (IB.prod IG) w₀ = coreAdd (IB.prod IG) w' c_br := by
    have h1 : canonicalFlip (IB.prod IG) w₀ =
        coreAdd (IB.prod IG) w'
          ((hw'_p.symm ▸ VectorField.mlieBracket (IB.prod IG) Xvec Yvec p :
            TangentSpace (IB.prod IG) w'.1.1)) :=
      canonicalFlip_tangentMap_vectorField_eq_coreAdd Xvec Yvec
        (hXsec_sm.mdifferentiableAt (by simp)) (hYsec_sm.mdifferentiableAt (by simp))
    refine h1.trans (congrArg (coreAdd (IB.prod IG) w') ?_)
    exact hbr_XY
  have htriv_flip_w₀ : conn.trivTTP (canonicalFlip (IB.prod IG) w₀) =
      ⟨p, canonicalFlip IB V₀, by rw [canonicalFlip_proj_proj, hV₀_fst], X, Y,
        conn.curvatureHor p v₁ u₂ + ⁅X, Y⁆⟩ := by
    have hc := conn.trivTTP_coreAdd w' u_br_w' (-conn.curvatureHor p u₂ v₁ + ⁅X, Y⁆)
    have hflip_B : coreAdd IB
        (tangentMap IB IB.tangent (fun b ↦ (⟨b, χ b⟩ : TangentBundle IB B)) ⟨b₀, η b₀⟩)
        (VectorField.mlieBracket IB χ η b₀) = canonicalFlip IB V₀ :=
      (canonicalFlip_tangentMap_vectorField_eq_coreAdd χ η hχ_md hη_md).symm
    rw [hflip_w₀]
    refine TrivDoubleTangent.ext (hc.1.trans hw'_pt) ?_
      (hc.2.2.1.trans hw'_a1) (hc.2.2.2.1.trans hw'_a2) ?_
    · refine hc.2.1.trans ?_
      have hcore_eq : coreAdd IB (conn.trivTTP w').ttang u_br_w' =
          coreAdd IB (tangentMap IB IB.tangent (fun b ↦ (⟨b, χ b⟩ : TangentBundle IB B))
            ⟨b₀, η b₀⟩) (VectorField.mlieBracket IB χ η b₀) := by
        have hgen : ∀ (z₁ z₂ : TangentBundle IB.tangent (TangentBundle IB B)) (hz : z₁ = z₂)
            (u₁ : TangentSpace IB z₁.1.1) (u₂' : TangentSpace IB z₂.1.1),
            (u₁ : EB) = (u₂' : EB) → coreAdd IB z₁ u₁ = coreAdd IB z₂ u₂' := by
          rintro z₁ _ rfl u₁ u₂' hu; exact congrArg (coreAdd IB z₁) hu
        exact hgen _ _ hw'_tt u_br_w' _ rfl
      exact hcore_eq.trans hflip_B
    · refine hc.2.2.2.2.trans ?_
      change (conn.trivTTP w').alg₃ + (-conn.curvatureHor p u₂ v₁ + ⁅X, Y⁆) =
        conn.curvatureHor p v₁ u₂ + ⁅X, Y⁆
      rw [hw'_a3, zero_add, curvatureHor_swap conn p v₁ u₂, neg_neg]
  have hf_pt : (conn.trivTTP (canonicalFlip (IB.prod IG) w₀)).point = p :=
    congrArg TrivDoubleTangent.point htriv_flip_w₀
  have hf_tt : (conn.trivTTP (canonicalFlip (IB.prod IG) w₀)).ttang = canonicalFlip IB V₀ :=
    congrArg TrivDoubleTangent.ttang htriv_flip_w₀
  have hf_a1 : (conn.trivTTP (canonicalFlip (IB.prod IG) w₀)).alg₁ = X :=
    congrArg TrivDoubleTangent.alg₁ htriv_flip_w₀
  have hf_a2 : (conn.trivTTP (canonicalFlip (IB.prod IG) w₀)).alg₂ = Y :=
    congrArg TrivDoubleTangent.alg₂ htriv_flip_w₀
  have hf_a3 : (conn.trivTTP (canonicalFlip (IB.prod IG) w₀)).alg₃ =
      conn.curvatureHor p v₁ u₂ + ⁅X, Y⁆ :=
    congrArg TrivDoubleTangent.alg₃ htriv_flip_w₀
  have hf_base : (canonicalFlip (IB.prod IG) w₀).1.1 = w₀.1.1 :=
    canonicalFlip_proj_proj (IB.prod IG) w₀
  let u_core_fw₀ : TangentSpace IB (principalProj G P (canonicalFlip (IB.prod IG) w₀).1.1) :=
    (congrArg (principalProj G P) hf_base).symm ▸ u_core_w₀
  let c_P_fw₀ : TangentSpace (IB.prod IG) (canonicalFlip (IB.prod IG) w₀).1.1 :=
    conn.horizontalLift (canonicalFlip (IB.prod IG) w₀).1.1 u_core_fw₀ +
      rightFundamentalVectorField (IB.prod IG) Z (canonicalFlip (IB.prod IG) w₀).1.1
  have hc_cast : (hf_base.symm ▸ c_P :
      TangentSpace (IB.prod IG) (canonicalFlip (IB.prod IG) w₀).1.1) = c_P_fw₀ := by
    have hgen : ∀ (q₁ q₂ : ManifoldTotalSpace G P) (hq : q₁ = q₂)
        (u₂' : TangentSpace IB (principalProj G P q₂)),
        (hq.symm ▸ (conn.horizontalLift q₂ u₂' + rightFundamentalVectorField (IB.prod IG) Z q₂) :
          TangentSpace (IB.prod IG) q₁) =
        conn.horizontalLift q₁ ((congrArg (principalProj G P) hq).symm ▸ u₂') +
          rightFundamentalVectorField (IB.prod IG) Z q₁ := by
      rintro q₁ _ rfl u₂'; rfl
    exact hgen _ _ hf_base u_core_w₀
  have hflip_c : canonicalFlip (IB.prod IG) w =
      coreAdd (IB.prod IG) (canonicalFlip (IB.prod IG) w₀) c_P_fw₀ := by
    rw [hw_core]
    refine (canonicalFlip_coreAdd (IB.prod IG) w₀ c_P).trans ?_
    refine TotalSpace.ext rfl (heq_of_eq (Prod.ext rfl (congrArg (_ + ·) ?_)))
    rw [← hc_cast]
    have hcast_m : ∀ (q₁ q₂ : ManifoldTotalSpace G P) (hq : q₁ = q₂)
        (v : TangentSpace (IB.prod IG) q₂),
        tangentSpaceCastModel (IB.prod IG) q₂ v =
          tangentSpaceCastModel (IB.prod IG) q₁ (hq.symm ▸ v) := by
      rintro q₁ _ rfl v; rfl
    exact hcast_m _ _ hf_base c_P
  have hc_final := conn.trivTTP_coreAdd (canonicalFlip (IB.prod IG) w₀) u_core_fw₀ Z
  refine (congrArg conn.trivTTP hflip_c).trans ?_
  refine TrivDoubleTangent.ext (hc_final.1.trans hf_pt) ?_
    (hc_final.2.2.1.trans hf_a1) (hc_final.2.2.2.1.trans hf_a2) ?_
  · refine hc_final.2.1.trans ?_
    have hV₀_base : V₀.1.1 = b₀ := congrArg TotalSpace.proj hV₀_fst
    let u_core_V₀ : TangentSpace IB V₀.1.1 := hV₀_base.symm ▸ u_core
    let u_core_fV₀ : TangentSpace IB (canonicalFlip IB V₀).1.1 :=
      (canonicalFlip_proj_proj IB V₀).symm ▸ u_core_V₀
    have hcast_m : ∀ (b₁ b₂ : B) (hb : b₁ = b₂) (x : TangentSpace IB b₂),
        tangentSpaceCastModel IB b₁ (hb.symm ▸ x) = tangentSpaceCastModel IB b₂ x := by
      rintro b₁ _ rfl x; rfl
    have hcore_eq : coreAdd IB (conn.trivTTP (canonicalFlip (IB.prod IG) w₀)).ttang u_core_fw₀ =
        coreAdd IB (canonicalFlip IB V₀) u_core_fV₀ := by
      have hgen : ∀ (z₁ z₂ : TangentBundle IB.tangent (TangentBundle IB B)) (hz : z₁ = z₂)
          (u₁ : TangentSpace IB z₁.1.1) (u₂' : TangentSpace IB z₂.1.1),
          tangentSpaceCastModel IB z₁.1.1 u₁ = tangentSpaceCastModel IB z₂.1.1 u₂' →
            coreAdd IB z₁ u₁ = coreAdd IB z₂ u₂' := by
        rintro z₁ _ rfl u₁ u₂' hu
        exact congrArg (coreAdd IB z₁) ((tangentSpaceCastModel IB z₁.1.1).injective hu)
      refine hgen _ _ hf_tt u_core_fw₀ u_core_fV₀ ?_
      exact (hcast_m _ _ (congrArg (principalProj G P) hf_base) u_core_w₀).trans
        ((hcast_m _ _ (congrArg (principalProj G P) hw₀_p) u_core).trans
          ((hcast_m V₀.1.1 b₀ hV₀_base u_core).symm.trans
            (hcast_m (canonicalFlip IB V₀).1.1 V₀.1.1
              (canonicalFlip_proj_proj IB V₀) u_core_V₀).symm))
    have hcore_V₀ : coreAdd IB V₀ u_core_V₀ = V := by
      refine TotalSpace.ext hV₀_fst (heq_of_eq (Prod.ext hV₀_snd_fst ?_))
      change V₀.2.2 + tangentSpaceCastModel IB V₀.1.1 u_core_V₀ = a_raw
      rw [hcast_m V₀.1.1 b₀ hV₀_base u_core]
      dsimp only [u_core]; rw [ContinuousLinearEquiv.apply_symm_apply, add_sub_cancel]
    have hflip_V₀ : coreAdd IB (canonicalFlip IB V₀) u_core_fV₀ =
        canonicalFlip IB (coreAdd IB V₀ u_core_V₀) := by
      refine Eq.trans ?_ (canonicalFlip_coreAdd IB V₀ u_core_V₀).symm
      refine TotalSpace.ext rfl (heq_of_eq (Prod.ext rfl (congrArg (_ + ·) ?_)))
      exact hcast_m (canonicalFlip IB V₀).1.1 V₀.1.1 (canonicalFlip_proj_proj IB V₀) u_core_V₀
    exact hcore_eq.trans (hflip_V₀.trans (congrArg (canonicalFlip IB) hcore_V₀))
  · refine hc_final.2.2.2.2.trans ?_
    let qV : TrivDoubleTangent IB IG G P := ⟨p, V, rfl, Y, X, Z⟩
    let eV₁ : (tauTM IB V).1 = principalProj G P p :=
      (congrArg TotalSpace.proj (tauTM_apply IB V)).trans rfl
    let eV₂ : (tangentTauM IB V).1 = principalProj G P p :=
      (tangentTauM_proj IB V).trans rfl
    have hcurv_eq :
        conn.curvatureHor p (eV₁ ▸ (tauTM IB V).2) (eV₂ ▸ (tangentTauM IB V).2) =
        conn.curvatureHor p v₁ u₂ := by
      have h1 : (eV₁ ▸ (tauTM IB V).2) = v₁ := by
        have hgen : ∀ (z : TangentBundle IB B) (hz : z = ⟨principalProj G P p, v₁⟩)
            (e : z.1 = principalProj G P p),
            (e ▸ z.2 : TangentSpace IB (principalProj G P p)) = v₁ := by
          rintro _ rfl e; cases e; rfl
        exact hgen (tauTM IB V) (tauTM_apply IB V) eV₁
      have h2 : (eV₂ ▸ (tangentTauM IB V).2 : TangentSpace IB (principalProj G P p)) = u₂ := by
        have hgen : ∀ (b₁ : B) (e : b₁ = principalProj G P p) (w : TangentSpace IB b₁),
            tangentSpaceCastModel IB (principalProj G P p) (e ▸ w) =
              tangentSpaceCastModel IB b₁ w := by
          rintro b₁ rfl w; rfl
        exact (tangentSpaceCastModel IB (principalProj G P p)).injective
          (hgen (tangentTauM IB V).1 eV₂ (tangentTauM IB V).2)
      exact congrArg₂ (conn.curvatureHor p) h1 h2
    have hκ_alg₃ := conn.trivKappaP_alg₃ qV
    change (conn.trivTTP (canonicalFlip (IB.prod IG) w₀)).alg₃ + Z = (conn.trivKappaP qV).alg₃
    rw [hf_a3, hκ_alg₃, hcurv_eq]
    abel

/-! ### Section 4.8: Dual curvature core covector `Ω^*` and trivialized Tulczyjew map `α̃_P` -/

/-- Dual curvature core covector `Ω^*_{(p, u)}(A) ∈ T^*_{π(p)} B` (`main.tex` L570–575), sending
`w ∈ T_{π(p)} B` to `A(Ω_p(u, w))`. -/
def PrincipalConnection.curvatureCoreCovec
    (conn : PrincipalConnection IB IG G P) (p : ManifoldTotalSpace G P)
    (u : TangentSpace IB (principalProj G P p))
    (A : StrongDual ℝ (GroupLieAlgebra IG G)) :
    TangentSpace IB (principalProj G P p) →L[ℝ] ℝ :=
  let ω₁ : TangentSpace (IB.prod IG) p [⋀^Fin 1]→L[ℝ] GroupLieAlgebra IG G :=
    (conn.curvature p).curryLeftTopological (conn.horizontalLift p u)
  let ω₁_clm : TangentSpace (IB.prod IG) p →L[ℝ] GroupLieAlgebra IG G :=
    (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace (IB.prod IG) p)
      (GroupLieAlgebra IG G) (0 : Fin 1)).symm ω₁
  A.comp (ω₁_clm.comp (conn.horizontalLift p))

@[simp] theorem PrincipalConnection.curvatureCoreCovec_apply
    (conn : PrincipalConnection IB IG G P) (p : ManifoldTotalSpace G P)
    (u w : TangentSpace IB (principalProj G P p))
    (A : StrongDual ℝ (GroupLieAlgebra IG G)) :
    conn.curvatureCoreCovec p u A w = A (conn.curvatureHor p u w) := by
  dsimp only [curvatureCoreCovec, ContinuousLinearMap.comp_apply]
  congr 1
  let ω₁ : TangentSpace (IB.prod IG) p [⋀^Fin 1]→L[ℝ] GroupLieAlgebra IG G :=
    (conn.curvature p).curryLeftTopological (conn.horizontalLift p u)
  let f := (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace (IB.prod IG) p)
    (GroupLieAlgebra IG G) (0 : Fin 1)).symm ω₁
  have hf : ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace (IB.prod IG) p)
      (GroupLieAlgebra IG G) (0 : Fin 1) f = ω₁ :=
    (ContinuousAlternatingMap.ofSubsingleton ℝ _
      (GroupLieAlgebra IG G) (0 : Fin 1)).apply_symm_apply ω₁
  have happ := congrArg (fun β : TangentSpace (IB.prod IG) p [⋀^Fin 1]→L[ℝ] GroupLieAlgebra IG G ↦
    β.toAlternatingMap ![conn.horizontalLift p w]) hf
  rw [ContinuousAlternatingMap.ofSubsingleton_toAlternatingMap] at happ
  have h1 : ω₁.toAlternatingMap ![conn.horizontalLift p w] =
      ((conn.curvature p).toAlternatingMap.curryLeft (conn.horizontalLift p u))
        ![conn.horizontalLift p w] := by
    have heq : ω₁.toAlternatingMap =
        (conn.curvature p).toAlternatingMap.curryLeft (conn.horizontalLift p u) :=
      ContinuousAlternatingMap.toAlternatingMap_curryLeftTopological
        (conn.curvature p) (conn.horizontalLift p u)
    exact DFunLike.congr_fun heq ![conn.horizontalLift p w]
  have h2 : ((conn.curvature p).toAlternatingMap.curryLeft (conn.horizontalLift p u))
        ![conn.horizontalLift p w] =
      conn.curvatureHor p u w := by
    rw [PrincipalConnection.curvatureHor_apply]
    exact AlternatingMap.curryLeft_apply_apply (conn.curvature p).toAlternatingMap
      (conn.horizontalLift p u) ![conn.horizontalLift p w]
  exact happ.trans (h1.trans h2)

/-- Right-equivariance of `Ω^*` (`main.tex` L1103, Remark 5.5):
`Ω^*_{(p g, u)}(Ad^*_g A) = Ω^*_{(p, u)}(A)` up to the canonical base-point equality
`π(p g) = π(p)`. -/
theorem PrincipalConnection.curvatureCoreCovec_op_smul
    (conn : PrincipalConnection IB IG G P) (g : G) (p : ManifoldTotalSpace G P)
    (u w : TangentSpace IB (principalProj G P p))
    (A : StrongDual ℝ (GroupLieAlgebra IG G)) :
    conn.curvatureCoreCovec (op g • p) ((principalProj_op_smul g p).symm ▸ u)
      (AdDual (IG := IG) g A) ((principalProj_op_smul g p).symm ▸ w) =
      conn.curvatureCoreCovec p u A w := by
  have hgen : ∀ (p' : ManifoldTotalSpace G P) (hp : p' = op g • p)
      (hb : principalProj G P p' = principalProj G P p),
      conn.curvatureCoreCovec p' (hb.symm ▸ u) (AdDual (IG := IG) g A) (hb.symm ▸ w) =
        AdDual (IG := IG) g A
          (conn.curvatureHor (op g • p) ((principalProj_op_smul g p).symm ▸ u)
            ((principalProj_op_smul g p).symm ▸ w)) := by
    rintro _ rfl hb
    have hproof : hb = principalProj_op_smul g p := Subsingleton.elim _ _
    subst hproof
    exact conn.curvatureCoreCovec_apply (op g • p) _ _ _
  rw [hgen (op g • p) rfl (principalProj_op_smul g p), conn.curvatureCoreCovec_apply]
  have hcurv := conn.curvature_op_smul g p (conn.horizontalLift p u) (conn.horizontalLift p w)
  have hl (z : TangentSpace IB (principalProj G P p)) :
      mfderiv (IB.prod IG) (IB.prod IG) (fun y ↦ op g • y) p (conn.horizontalLift p z) =
        conn.horizontalLift (op g • p) ((principalProj_op_smul g p).symm ▸ z) := by
    apply conn.horizontalLift_unique
    · rw [mfderiv_principalProj_comp_op_smul, conn.mfderiv_principalProj_horizontalLift]
      apply (tangentSpaceCastModel IB (principalProj G P (op g • p))).injective
      have hcast : ∀ (b₁ b₂ : B) (hb : b₁ = b₂) (y : TangentSpace IB b₂),
          tangentSpaceCastModel IB b₁ (hb.symm ▸ y) = tangentSpaceCastModel IB b₂ y := by
        rintro b₁ _ rfl y; rfl
      exact (hcast _ _ (principalProj_op_smul g p) z).symm
    · rw [conn.evalLinear_op_smul, conn.evalLinear_horizontalLift, map_zero]
  rw [hl u, hl w, ← PrincipalConnection.curvatureHor_apply,
    ← PrincipalConnection.curvatureHor_apply] at hcurv
  rw [hcurv, AdDual_apply_adjoint_inv]

/-- Trivialized Tulczyjew isomorphism `α̃_P` (`\eqref{eq:triv_alpha}`, `main.tex` L582–583):
`(p, φ, A, Y, B) ↦ (p, α_B(φ) ˙+ Ω^*_φ(A), Y, B - ad^*_Y(A), A)`. -/
@[expose] def PrincipalConnection.trivAlphaP [FiniteDimensional ℝ EG]
    (conn : PrincipalConnection IB IG G P)
    (q : TrivTangentCotangent IB IG G P) : TrivCotangentTangent IB IG G P :=
  let hu : (tangentPiM IB q.ttcot).1 = principalProj G P q.point :=
    (tangentPiM_proj IB q.ttcot).trans q.base_eq
  let u : TangentSpace IB (principalProj G P q.point) := hu ▸ (tangentPiM IB q.ttcot).2
  let hα : (tulczyjewAlpha IB q.ttcot).1.1 = principalProj G P q.point :=
    (congrArg TotalSpace.proj (tulczyjewAlpha_proj IB q.ttcot)).trans hu
  let η : TangentSpace IB (tulczyjewAlpha IB q.ttcot).1.1 →L[ℝ] ℝ :=
    hα.symm ▸ conn.curvatureCoreCovec q.point u q.coad
  { point := q.point
    cotang := cotangentTangentCoreAdd IB (tulczyjewAlpha IB q.ttcot) η
    base_eq := (congrArg TotalSpace.proj
      (cotangentTangentCoreAdd_proj IB (tulczyjewAlpha IB q.ttcot) η)).trans hα
    alg := q.alg
    coad₁ := q.coadDot - adDual (IG := IG) q.alg q.coad
    coad₂ := q.coad }

@[simp] theorem PrincipalConnection.trivAlphaP_point [FiniteDimensional ℝ EG]
    (conn : PrincipalConnection IB IG G P) (q : TrivTangentCotangent IB IG G P) :
    (conn.trivAlphaP q).point = q.point := by rfl

@[simp] theorem PrincipalConnection.trivAlphaP_cotang [FiniteDimensional ℝ EG]
    (conn : PrincipalConnection IB IG G P) (q : TrivTangentCotangent IB IG G P) :
    (conn.trivAlphaP q).cotang =
      cotangentTangentCoreAdd IB (tulczyjewAlpha IB q.ttcot)
        (((congrArg TotalSpace.proj (tulczyjewAlpha_proj IB q.ttcot)).trans
          ((tangentPiM_proj IB q.ttcot).trans q.base_eq)).symm ▸
            conn.curvatureCoreCovec q.point
              (((tangentPiM_proj IB q.ttcot).trans q.base_eq) ▸ (tangentPiM IB q.ttcot).2)
              q.coad) := by rfl

@[simp] theorem PrincipalConnection.trivAlphaP_alg [FiniteDimensional ℝ EG]
    (conn : PrincipalConnection IB IG G P) (q : TrivTangentCotangent IB IG G P) :
    (conn.trivAlphaP q).alg = q.alg := by rfl

@[simp] theorem PrincipalConnection.trivAlphaP_coad₁ [FiniteDimensional ℝ EG]
    (conn : PrincipalConnection IB IG G P) (q : TrivTangentCotangent IB IG G P) :
    (conn.trivAlphaP q).coad₁ = q.coadDot - adDual (IG := IG) q.alg q.coad := by rfl

@[simp] theorem PrincipalConnection.trivAlphaP_coad₂ [FiniteDimensional ℝ EG]
    (conn : PrincipalConnection IB IG G P) (q : TrivTangentCotangent IB IG G P) :
    (conn.trivAlphaP q).coad₂ = q.coad := by rfl

/-- Inverse of the trivialized Tulczyjew isomorphism `α̃_P⁻¹`:
`(p, ρ, Y, C₁, A) ↦ (p, α_B⁻¹(ρ) ˙- Ω^*_{(p, ρ)}(A), A, Y, C₁ + ad^*_Y(A))`. -/
@[expose] def PrincipalConnection.trivAlphaPInv [FiniteDimensional ℝ EG]
    (conn : PrincipalConnection IB IG G P)
    (r : TrivCotangentTangent IB IG G P) : TrivTangentCotangent IB IG G P :=
  let hu : (piTM IB r.cotang).1 = principalProj G P r.point :=
    (congrArg TotalSpace.proj (piTM_apply IB r.cotang)).trans r.base_eq
  let u : TangentSpace IB (principalProj G P r.point) := hu ▸ (piTM IB r.cotang).2
  let hα : (tulczyjewAlphaInv IB r.cotang).1.1 = principalProj G P r.point :=
    ((congrArg TotalSpace.proj (tulczyjewAlphaInv_proj IB r.cotang)).trans
      (xiTStarM_proj IB r.cotang)).trans r.base_eq
  let η : TangentSpace IB (tulczyjewAlphaInv IB r.cotang).1.1 →L[ℝ] ℝ :=
    hα.symm ▸ conn.curvatureCoreCovec r.point u r.coad₂
  { point := r.point
    ttcot := tangentCotangentCoreSub IB (tulczyjewAlphaInv IB r.cotang) η
    base_eq := (congrArg TotalSpace.proj
      (tangentCotangentCoreSub_proj IB (tulczyjewAlphaInv IB r.cotang) η)).trans hα
    coad := r.coad₂
    alg := r.alg
    coadDot := r.coad₁ + adDual (IG := IG) r.alg r.coad₂ }

@[simp] theorem PrincipalConnection.trivAlphaP_left_inv [FiniteDimensional ℝ EG]
    (conn : PrincipalConnection IB IG G P) (q : TrivTangentCotangent IB IG G P) :
    conn.trivAlphaPInv (conn.trivAlphaP q) = q := by
  rcases q with ⟨p, ⟨⟨b, φ0⟩, φv⟩, hbase, A, Y, Bdot⟩
  dsimp only at hbase; subst b
  let φ : TangentBundle (IB.prod 𝓘(ℝ, EB →L[ℝ] ℝ)) (CotangentBundle IB B) :=
    ⟨⟨principalProj G P p, φ0⟩, φv⟩
  let q₀ : TrivTangentCotangent IB IG G P := ⟨p, φ, rfl, A, Y, Bdot⟩
  let r₀ := conn.trivAlphaP q₀
  refine TrivTangentCotangent.ext rfl ?_ rfl rfl (sub_add_cancel Bdot _)
  let hu_φ : (tangentPiM IB φ).1 = principalProj G P p := (tangentPiM_proj IB φ).trans rfl
  let hu_r : (piTM IB r₀.cotang).1 = principalProj G P p :=
    (congrArg TotalSpace.proj (piTM_apply IB r₀.cotang)).trans r₀.base_eq
  have hu₁_eq : (hu_r ▸ (piTM IB r₀.cotang).2 : TangentSpace IB (principalProj G P p)) =
      (hu_φ ▸ (tangentPiM IB φ).2) := by
    have hgen : ∀ (z₁ z₂ : TangentBundle IB B) (hz : z₁ = z₂)
        (e₁ : z₁.1 = principalProj G P p) (e₂ : z₂.1 = principalProj G P p),
        (e₁ ▸ z₁.2 : TangentSpace IB (principalProj G P p)) = (e₂ ▸ z₂.2) := by
      rintro z₁ _ rfl e₁ e₂; cases Subsingleton.elim e₁ e₂; rfl
    exact hgen (piTM IB r₀.cotang) (tangentPiM IB φ)
      ((piTM_cotangentTangentCoreAdd IB (tulczyjewAlpha IB φ) _).trans (piTM_tulczyjewAlpha IB φ))
      hu_r hu_φ
  let η₀ : TangentSpace IB (principalProj G P p) →L[ℝ] ℝ :=
    conn.curvatureCoreCovec p (hu_φ ▸ (tangentPiM IB φ).2) A
  let hα_φ : (tulczyjewAlpha IB φ).1.1 = principalProj G P p :=
    (congrArg TotalSpace.proj (tulczyjewAlpha_proj IB φ)).trans hu_φ
  have hr₀_cot : r₀.cotang = cotangentTangentCoreAdd IB (tulczyjewAlpha IB φ) (hα_φ.symm ▸ η₀) :=
    rfl
  have hinv_cot : tulczyjewAlphaInv IB r₀.cotang =
      tangentCotangentCoreAdd IB φ ((rfl : φ.1.1 = principalProj G P p).symm ▸ η₀) := by
    rw [hr₀_cot]
    have h1 := tulczyjewAlphaInv_coreAdd IB (tulczyjewAlpha IB φ) (hα_φ.symm ▸ η₀)
    have h2 : tangentCotangentCoreAdd IB (tulczyjewAlphaInv IB (tulczyjewAlpha IB φ))
        (hα_φ.symm ▸ η₀) =
        tangentCotangentCoreAdd IB φ ((rfl : φ.1.1 = principalProj G P p).symm ▸ η₀) := by
      have hgen : ∀ (t₁ t₂ : TangentBundle (IB.prod 𝓘(ℝ, EB →L[ℝ] ℝ)) (CotangentBundle IB B))
          (ht : t₁ = t₂) (e₁ : t₁.1.1 = principalProj G P p) (e₂ : t₂.1.1 = principalProj G P p),
          tangentCotangentCoreAdd IB t₁ (e₁.symm ▸ η₀) =
            tangentCotangentCoreAdd IB t₂ (e₂.symm ▸ η₀) := by
        rintro t₁ _ rfl e₁ e₂; cases Subsingleton.elim e₁ e₂; rfl
      exact hgen _ _ (tulczyjewAlpha_left_inv IB φ) hα_φ rfl
    exact h1.trans h2
  have hsub_eq : (conn.trivAlphaPInv r₀).ttcot =
      tangentCotangentCoreSub IB
        (tangentCotangentCoreAdd IB φ ((rfl : φ.1.1 = principalProj G P p).symm ▸ η₀))
        ((rfl : φ.1.1 = principalProj G P p).symm ▸ η₀) := by
    let hα_r : (tulczyjewAlphaInv IB r₀.cotang).1.1 = principalProj G P p :=
      ((congrArg TotalSpace.proj (tulczyjewAlphaInv_proj IB r₀.cotang)).trans
        (xiTStarM_proj IB r₀.cotang)).trans r₀.base_eq
    change tangentCotangentCoreSub IB (tulczyjewAlphaInv IB r₀.cotang)
        (hα_r.symm ▸ conn.curvatureCoreCovec p (hu_r ▸ (piTM IB r₀.cotang).2) A) = _
    rw [hu₁_eq]
    have hgen : ∀ (t₁ t₂ : TangentBundle (IB.prod 𝓘(ℝ, EB →L[ℝ] ℝ)) (CotangentBundle IB B))
        (ht : t₁ = t₂) (e₁ : t₁.1.1 = principalProj G P p) (e₂ : t₂.1.1 = principalProj G P p),
        tangentCotangentCoreSub IB t₁ (e₁.symm ▸ η₀) =
          tangentCotangentCoreSub IB t₂ (e₂.symm ▸ η₀) := by
      rintro t₁ _ rfl e₁ e₂; cases Subsingleton.elim e₁ e₂; rfl
    exact hgen _ _ hinv_cot hα_r rfl
  exact hsub_eq.trans (tangentCotangentCoreSub_add_cancel IB φ _)

@[simp] theorem PrincipalConnection.trivAlphaP_right_inv [FiniteDimensional ℝ EG]
    (conn : PrincipalConnection IB IG G P) (r : TrivCotangentTangent IB IG G P) :
    conn.trivAlphaP (conn.trivAlphaPInv r) = r := by
  rcases r with ⟨p, ⟨⟨b, v₀⟩, ρv⟩, hbase, Y, C₁, A⟩
  dsimp only at hbase; subst b
  let ρ : CotangentBundle IB.tangent (TangentBundle IB B) :=
    ⟨⟨principalProj G P p, v₀⟩, ρv⟩
  let r₀ : TrivCotangentTangent IB IG G P := ⟨p, ρ, rfl, Y, C₁, A⟩
  let q₀ := conn.trivAlphaPInv r₀
  refine TrivCotangentTangent.ext rfl ?_ rfl (add_sub_cancel_right C₁ _) rfl
  let hu_ρ : (piTM IB ρ).1 = principalProj G P p :=
    (congrArg TotalSpace.proj (piTM_apply IB ρ)).trans rfl
  let hu_q : (tangentPiM IB q₀.ttcot).1 = principalProj G P p :=
    (tangentPiM_proj IB q₀.ttcot).trans q₀.base_eq
  have hu₁_eq : (hu_q ▸ (tangentPiM IB q₀.ttcot).2 : TangentSpace IB (principalProj G P p)) =
      (hu_ρ ▸ (piTM IB ρ).2) := by
    have hgen : ∀ (z₁ z₂ : TangentBundle IB B) (hz : z₁ = z₂)
        (e₁ : z₁.1 = principalProj G P p) (e₂ : z₂.1 = principalProj G P p),
        (e₁ ▸ z₁.2 : TangentSpace IB (principalProj G P p)) = (e₂ ▸ z₂.2) := by
      rintro z₁ _ rfl e₁ e₂; cases Subsingleton.elim e₁ e₂; rfl
    exact hgen (tangentPiM IB q₀.ttcot) (piTM IB ρ)
      ((tangentPiM_tangentCotangentCoreSub IB (tulczyjewAlphaInv IB ρ) _).trans
        (tangentPiM_tulczyjewAlphaInv IB ρ)) hu_q hu_ρ
  let η₀ : TangentSpace IB (principalProj G P p) →L[ℝ] ℝ :=
    conn.curvatureCoreCovec p (hu_ρ ▸ (piTM IB ρ).2) A
  let hα_ρ : (tulczyjewAlphaInv IB ρ).1.1 = principalProj G P p :=
    ((congrArg TotalSpace.proj (tulczyjewAlphaInv_proj IB ρ)).trans (xiTStarM_proj IB ρ)).trans rfl
  have hq₀_ttc : q₀.ttcot = tangentCotangentCoreSub IB (tulczyjewAlphaInv IB ρ) (hα_ρ.symm ▸ η₀) :=
    rfl
  have hα_ttc : tulczyjewAlpha IB q₀.ttcot =
      cotangentTangentCoreSub IB ρ ((rfl : ρ.1.1 = principalProj G P p).symm ▸ η₀) := by
    rw [hq₀_ttc]
    have h1 := tulczyjewAlpha_coreSub IB (tulczyjewAlphaInv IB ρ) (hα_ρ.symm ▸ η₀)
    have h2 : cotangentTangentCoreSub IB (tulczyjewAlpha IB (tulczyjewAlphaInv IB ρ))
        (hα_ρ.symm ▸ η₀) =
        cotangentTangentCoreSub IB ρ ((rfl : ρ.1.1 = principalProj G P p).symm ▸ η₀) := by
      have hgen : ∀ (c₁ c₂ : CotangentBundle IB.tangent (TangentBundle IB B))
          (hc : c₁ = c₂) (e₁ : c₁.1.1 = principalProj G P p) (e₂ : c₂.1.1 = principalProj G P p),
          cotangentTangentCoreSub IB c₁ (e₁.symm ▸ η₀) =
            cotangentTangentCoreSub IB c₂ (e₂.symm ▸ η₀) := by
        rintro c₁ _ rfl e₁ e₂; cases Subsingleton.elim e₁ e₂; rfl
      exact hgen _ _ (tulczyjewAlpha_right_inv IB ρ) hα_ρ rfl
    exact h1.trans h2
  have hadd_eq : (conn.trivAlphaP q₀).cotang =
      cotangentTangentCoreAdd IB
        (cotangentTangentCoreSub IB ρ ((rfl : ρ.1.1 = principalProj G P p).symm ▸ η₀))
        ((rfl : ρ.1.1 = principalProj G P p).symm ▸ η₀) := by
    let hα_q : (tulczyjewAlpha IB q₀.ttcot).1.1 = principalProj G P p :=
      (congrArg TotalSpace.proj (tulczyjewAlpha_proj IB q₀.ttcot)).trans hu_q
    change cotangentTangentCoreAdd IB (tulczyjewAlpha IB q₀.ttcot)
        (hα_q.symm ▸ conn.curvatureCoreCovec p (hu_q ▸ (tangentPiM IB q₀.ttcot).2) A) = _
    rw [hu₁_eq]
    have hgen : ∀ (c₁ c₂ : CotangentBundle IB.tangent (TangentBundle IB B))
        (hc : c₁ = c₂) (e₁ : c₁.1.1 = principalProj G P p) (e₂ : c₂.1.1 = principalProj G P p),
        cotangentTangentCoreAdd IB c₁ (e₁.symm ▸ η₀) =
          cotangentTangentCoreAdd IB c₂ (e₂.symm ▸ η₀) := by
      rintro c₁ _ rfl e₁ e₂; cases Subsingleton.elim e₁ e₂; rfl
    exact hgen _ _ hα_ttc hα_q rfl
  exact hadd_eq.trans (cotangentTangentCoreAdd_sub_cancel IB ρ _)

/-- `α̃_P` packaged as an equivalence `TrivTangentCotangent ≃ TrivCotangentTangent`. -/
def PrincipalConnection.trivAlphaPEquiv [FiniteDimensional ℝ EG]
    (conn : PrincipalConnection IB IG G P) :
    TrivTangentCotangent IB IG G P ≃ TrivCotangentTangent IB IG G P where
  toFun := conn.trivAlphaP
  invFun := conn.trivAlphaPInv
  left_inv := conn.trivAlphaP_left_inv
  right_inv := conn.trivAlphaP_right_inv

/-- **Defining pairing identity `\eqref{eq:tulczyjew_iso_def}` (`main.tex` L549–584)**:
`⟨α̃_P(φ̃), ṽ⟩ = ⟨⟨φ̃, κ̃_P(ṽ)⟩⟩` for all compatible `φ̃` and `ṽ`. -/
theorem PrincipalConnection.trivAlphaP_pairing [FiniteDimensional ℝ EG]
    (conn : PrincipalConnection IB IG G P)
    (p : ManifoldTotalSpace G P)
    (φ : TangentBundle (IB.prod 𝓘(ℝ, EB →L[ℝ] ℝ)) (CotangentBundle IB B))
    (hφ : φ.1.1 = principalProj G P p)
    (V : TangentSpace IB.tangent (tangentPiM IB φ))
    (A Bdot : StrongDual ℝ (GroupLieAlgebra IG G))
    (Y X Z : GroupLieAlgebra IG G) :
    let : CompleteSpace EG := FiniteDimensional.completeSpace ℝ EG
    let : LieGroup IG (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)
    let hu : (tangentPiM IB φ).1 = principalProj G P p := (tangentPiM_proj IB φ).trans hφ
    let φtilde : TrivTangentCotangent IB IG G P := ⟨p, φ, hφ, A, Y, Bdot⟩
    let vtilde : TrivDoubleTangent IB IG G P := ⟨p, ⟨tangentPiM IB φ, V⟩, hu, Y, X, Z⟩
    let αtilde := conn.trivAlphaP φtilde
    let κv := conn.trivKappaP vtilde
    ((tulczyjewAlpha IB φ).2 ((tulczyjewAlpha_proj IB φ).symm ▸ V) +
      (hu.symm ▸ conn.curvatureCoreCovec p (hu ▸ (tangentPiM IB φ).2) A)
        (mfderiv IB.tangent IB (Bundle.TotalSpace.proj : TangentBundle IB B → B)
          (tangentPiM IB φ) V)) +
      αtilde.coad₁ X + αtilde.coad₂ Z =
    tangentCotangentPairing IB φ κv.ttang + A κv.alg₃ + Bdot κv.alg₁ := by
  intro _ _ hu φtilde vtilde αtilde κv
  rcases φ with ⟨⟨b, φ0⟩, φv⟩
  dsimp only at hφ; subst b
  let φ' : TangentBundle (IB.prod 𝓘(ℝ, EB →L[ℝ] ℝ)) (CotangentBundle IB B) :=
    ⟨⟨principalProj G P p, φ0⟩, φv⟩
  have hα : (tulczyjewAlpha IB φ').2 ((tulczyjewAlpha_proj IB φ').symm ▸ V) =
      tangentCotangentPairing IB φ' (canonicalFlip IB ⟨tangentPiM IB φ', V⟩) := by
    have hp := tulczyjewAlpha_pairing IB φ' ((tulczyjewAlpha_proj IB φ').symm ▸ V)
    have hmk : (⟨(tulczyjewAlpha IB φ').1, (tulczyjewAlpha_proj IB φ').symm ▸ V⟩ :
        TangentBundle IB.tangent (TangentBundle IB B)) = ⟨tangentPiM IB φ', V⟩ := by
      have hgen : ∀ (z₁ z₂ : TangentBundle IB B) (hz : z₁ = z₂) (v : TangentSpace IB.tangent z₂),
          (⟨z₁, hz ▸ v⟩ : TangentBundle IB.tangent (TangentBundle IB B)) = ⟨z₂, v⟩ := by
        rintro z₁ _ rfl v; rfl
      exact hgen _ _ (tulczyjewAlpha_proj IB φ') V
    rwa [hmk] at hp
  have hcurv_eval : (hu.symm ▸ conn.curvatureCoreCovec p (hu ▸ (tangentPiM IB φ').2) A)
      (mfderiv IB.tangent IB (Bundle.TotalSpace.proj : TangentBundle IB B → B)
        (tangentPiM IB φ') V) =
      A (conn.curvatureHor p (hu ▸ (tangentPiM IB φ').2)
        (hu ▸ mfderiv IB.tangent IB (Bundle.TotalSpace.proj : TangentBundle IB B → B)
          (tangentPiM IB φ') V)) := by
    have hgen : ∀ (b₁ : B) (hb : b₁ = principalProj G P p)
        (f : TangentSpace IB (principalProj G P p) →L[ℝ] ℝ)
        (w : TangentSpace IB b₁), (hb.symm ▸ f) w = f (hb ▸ w) := by rintro b₁ rfl f w; rfl
    rw [hgen _ hu _ _, conn.curvatureCoreCovec_apply]
  have htau1 : (((congrArg TotalSpace.proj (tauTM_apply IB ⟨tangentPiM IB φ', V⟩)).trans hu) ▸
      (tauTM IB ⟨tangentPiM IB φ', V⟩).2) = (hu ▸ (tangentPiM IB φ').2) := by
    have hgen : ∀ (z₁ z₂ : TangentBundle IB B) (hz : z₁ = z₂)
        (e₁ : z₁.1 = principalProj G P p) (e₂ : z₂.1 = principalProj G P p),
        (e₁ ▸ z₁.2 : TangentSpace IB (principalProj G P p)) = (e₂ ▸ z₂.2) := by
      rintro z₁ _ rfl e₁ e₂; cases Subsingleton.elim e₁ e₂; rfl
    exact hgen (tauTM IB ⟨tangentPiM IB φ', V⟩) (tangentPiM IB φ')
      (tauTM_apply IB ⟨tangentPiM IB φ', V⟩)
      ((congrArg TotalSpace.proj (tauTM_apply IB ⟨tangentPiM IB φ', V⟩)).trans hu) hu
  have htau2 : (((tangentTauM_proj IB ⟨tangentPiM IB φ', V⟩).trans hu) ▸
      (tangentTauM IB ⟨tangentPiM IB φ', V⟩).2) =
      (hu ▸ mfderiv IB.tangent IB (Bundle.TotalSpace.proj : TangentBundle IB B → B)
        (tangentPiM IB φ') V) := by
    apply (tangentSpaceCastModel IB (principalProj G P p)).injective
    have hcast : ∀ (b₁ : B) (hb : b₁ = principalProj G P p) (w : TangentSpace IB b₁),
        tangentSpaceCastModel IB (principalProj G P p) (hb ▸ w) = tangentSpaceCastModel IB b₁ w :=
      by rintro b₁ rfl w; rfl
    have hmfd_V : tangentSpaceCastModel IB (tangentPiM IB φ').1
        (mfderiv IB.tangent IB (Bundle.TotalSpace.proj : TangentBundle IB B → B)
          (tangentPiM IB φ') V) =
        (⟨tangentPiM IB φ', V⟩ : TangentBundle IB.tangent (TangentBundle IB B)).2.1 := by
      have : IsManifold IB 0 B := IsManifold.of_le (n := ∞) (by simp)
      have : IsManifold IB (0 + 1) B := IsManifold.of_le (n := ∞) (by simp)
      have : ContMDiffVectorBundle 0 EB (TangentSpace IB : B → Type _) IB :=
        TangentBundle.contMDiffVectorBundle (n := 0)
      have : IsManifold IB.tangent 0 (TangentBundle IB B) := inferInstance
      have hmfd : (mfderiv IB.tangent IB (Bundle.TotalSpace.proj : TangentBundle IB B → B)
          (tangentPiM IB φ') : (EB × EB) →L[ℝ] EB) = ContinuousLinearMap.fst ℝ EB EB :=
        Bundle.mfderiv_proj (IB := IB) (F := EB) (V := TangentSpace IB) (tangentPiM IB φ')
      exact DFunLike.congr_fun hmfd V
    exact (hcast (tangentTauM IB ⟨tangentPiM IB φ', V⟩).1
        ((tangentTauM_proj IB ⟨tangentPiM IB φ', V⟩).trans hu)
        (tangentTauM IB ⟨tangentPiM IB φ', V⟩).2).trans
      ((tangentTauM_snd IB (⟨tangentPiM IB φ', V⟩ :
          TangentBundle IB.tangent (TangentBundle IB B))).trans
        (hmfd_V.symm.trans
          (hcast (tangentPiM IB φ').1 hu
            (mfderiv IB.tangent IB (Bundle.TotalSpace.proj : TangentBundle IB B → B)
              (tangentPiM IB φ') V)).symm))
  have hκ_alg₃ : κv.alg₃ =
      Z + conn.curvatureHor p (hu ▸ (tangentPiM IB φ').2)
        (hu ▸ mfderiv IB.tangent IB (Bundle.TotalSpace.proj : TangentBundle IB B → B)
          (tangentPiM IB φ') V) + ⁅X, Y⁆ := by
    change Z + conn.curvatureHor p _ _ + ⁅X, Y⁆ = _
    rw [htau1, htau2]
  have hκ_tt : κv.ttang = canonicalFlip IB ⟨tangentPiM IB φ', V⟩ := rfl
  have hκ_a1 : κv.alg₁ = X := rfl
  have hα_c1 : αtilde.coad₁ = Bdot - adDual (IG := IG) Y A := rfl
  have hα_c2 : αtilde.coad₂ = A := rfl
  rw [hcurv_eval, hα, hκ_tt, hκ_alg₃, hκ_a1, hα_c1, hα_c2]
  simp only [sub_apply, map_add, adDual_apply]
  have hskew : A ⁅X, Y⁆ = -A ⁅Y, X⁆ := by rw [← lie_skew X Y, map_neg]
  linarith

end BaseVars

end Papers.arxiv_2401_01700

end
